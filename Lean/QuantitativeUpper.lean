module

public import SharpAsymptotic

@[expose] public section

namespace Hypertree.Portal

theorem scale_parametric_upper {n j:Nat} (L:6^j≤n) (U:n<6^(j+1))
    (K:2000*deckWidth j≤n) :
    ∃ H, EdgeMaximal n H ∧ 8*H.length≤n*n+2048*(deckWidth j*n) := by
  obtain ⟨r,e,B,E,N⟩:=choose_order K U
  exact parametric_upper B E N (squared_digits_le L)

theorem pow_comparison {a b i:Nat} (H:a≤b) : a^i≤b^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.pow_succ,Nat.pow_succ]
    exact Nat.mul_le_mul ih H

theorem pow_swap (a u j:Nat) : (a^j)^u=(a^u)^j := by
  rw [←Nat.pow_mul,←Nat.pow_mul,Nat.mul_comm]

theorem large_scale_width {n j:Nat} (L:6^j≤n) (J:13≤j) :
    2000*deckWidth j≤n := by
  have T:6000≤2^13 := by decide
  have H:=Nat.le_trans T (Nat.pow_le_pow_right (n:=2) (by decide) J)
  have H2:=Nat.mul_le_mul_right (3^j) H
  have E : 6^j=2^j*(3^j) := by rw [←Nat.mul_pow]
  rw [E] at L
  unfold deckWidth
  rw [Nat.pow_succ]
  calc
    _ = (2000*3)*3^j := by ac_rfl
    _ ≤ n := Nat.le_trans H2 L

/-- Integer power version of the quantitative error. The hypothesis
    3^u≤6^v lets a caller choose any rational exponent v/u above log₆ 3. -/
theorem power_upper_error {u v:Nat} (X:3^u≤6^v) :
    ∀ n≥6^13, ∃ H, EdgeMaximal n H ∧
      (8*H.length-n*n)^u≤6144^u*n^(u+v) := by
  intro n hn
  have nn:0<n := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hn
  obtain ⟨j,L,U⟩:=six_scale n nn
  have jj:13≤j := by
    by_cases E:13≤j
    · exact E
    · have t:j+1≤13 := by omega
      have V:=Nat.pow_le_pow_right (n:=6) (by decide) t
      omega
  obtain ⟨H,H0,M⟩:=scale_parametric_upper L U (large_scale_width L jj)
  refine ⟨H,H0,?_⟩
  have D:8*H.length-n*n≤2048*(deckWidth j*n) := by omega
  have Q: (3^j)^u≤n^v := by
    rw [pow_swap 3 u j]
    have A:=pow_comparison (i:=j) X
    have B:=pow_comparison (i:=v) L
    rw [pow_swap 6 j v] at A
    exact Nat.le_trans A B
  have E:(2048*(deckWidth j*n))^u=(6144^u)*((3^j)^u*n^u) := by
    unfold deckWidth
    rw [Nat.pow_succ]
    have e : 2048*(3^j*3*n)=6144*(3^j*n) := by
      calc
        _=(2048*3)*(3^j*n) := by ac_rfl
        _=_ := rfl
    rw [e,Nat.mul_pow,Nat.mul_pow]
  have A:=pow_comparison (i:=u) D
  rw [E] at A
  have T:=Nat.mul_le_mul_left (6144^u) (Nat.mul_le_mul_right (n^u) Q)
  rw [←Nat.pow_add,Nat.add_comm v u] at T
  exact Nat.le_trans A T

theorem power_upper_21_13 :
    ∀ n≥6^13, ∃ H, EdgeMaximal n H ∧
      (8*H.length-n*n)^13≤6144^13*n^21 := power_upper_error (u:=13) (v:=8) (by decide)

end Hypertree.Portal

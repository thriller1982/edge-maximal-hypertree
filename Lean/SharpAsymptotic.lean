import UpperMain

namespace Hypertree

def AttainsMinimum (n:Nat) (H:List Triple) : Prop :=
  EdgeMaximal n H ∧ ∀ J, EdgeMaximal n J → H.length≤J.length

theorem exists_edge_minimum {n:Nat} {H:List Triple} (E:EdgeMaximal n H) :
    ∃ K, AttainsMinimum n K := by
  classical
  have witness (s:Nat) : (∃ K, EdgeMaximal n K ∧ K.length≤s) →
      ∃ K, AttainsMinimum n K := by
    induction s with
    | zero =>
      rintro ⟨K,HK,L⟩
      exact ⟨K,HK,by intro _ _; omega⟩
    | succ s IH =>
      rintro ⟨K,HK,L⟩
      by_cases V : ∃ J, EdgeMaximal n J ∧ J.length≤s
      · exact IH V
      · refine ⟨K,HK,?_⟩
        intro J HJ
        have H : ¬ J.length≤s := fun h=>V ⟨J,HJ,h⟩
        omega
  exact witness H.length ⟨H,E,by omega⟩

theorem scaled_edge_lower {n C:Nat} {H:List Triple} (W:EdgeMaximal n H) (L:31*C≤5*n) :
    C*(n*n)≤8*C*H.length+n*n := by
  have V:=edgeMaximal_lower_linear W
  have C0:=Nat.mul_le_mul_left C V
  have C1:=Nat.mul_le_mul_right n L
  rw [Nat.mul_add] at C0
  have A : C*(5*(n*n))=5*(C*(n*n)) := by ac_rfl
  have B : C*(40*H.length)=5*(8*C*H.length) := by
    calc
      _=40*(C*H.length) := by ac_rfl
      _=(5*8)*(C*H.length) := rfl
      _=_ := by ac_rfl
  have D : C*(31*n)=31*C*n := by ac_rfl
  have E : 5*n*n=5*(n*n) := by ac_rfl
  rw [A,B,D] at C0
  rw [E] at C1
  omega

/-- Ratios of minimum edge counts to n² converge to 1/8, expressed
    using natural-number inequalities and arbitrary reciprocal tolerances. -/
theorem sharp_asymptotic (C:Nat) :
    ∃ threshold, ∀ n≥threshold, ∃ H, AttainsMinimum n H ∧
      C*(n*n)≤8*C*H.length+n*n ∧ 8*C*H.length≤(C+1)*(n*n) := by
  obtain ⟨N,HN⟩:=Portal.eventual_upper C
  refine ⟨max N (31*C+1),?_⟩
  intro n hn
  obtain ⟨K,HK,L⟩:=HN n (Nat.le_trans (Nat.le_max_left ..) hn)
  obtain ⟨H,HH⟩:=exists_edge_minimum HK
  have T:=Nat.le_trans (Nat.le_max_right N (31*C+1)) hn
  have U:=Nat.mul_le_mul_left (8*C) (HH.2 _ HK)
  exact ⟨H,HH,scaled_edge_lower HH.1 (by omega),Nat.le_trans U L⟩

/-- For every linear-error constant L, counterexamples to the published
    conjectured inequality occur at all sufficiently large orders. -/
theorem conjecture10_false (L:Nat) :
    ∃ threshold, ∀ n≥threshold, ∃ H, EdgeMaximal n H ∧
      4*H.length+4*L*n<n*(n-1) := by
  obtain ⟨N,HN⟩:=Portal.eventual_upper 2
  refine ⟨max N (16*L+5),?_⟩
  intro n hn
  obtain ⟨K,HK,M⟩:=HN n (Nat.le_trans (Nat.le_max_left ..) hn)
  have T:=Nat.le_trans (Nat.le_max_right N (16*L+5)) hn
  have P:1≤n := by omega
  have H : 16*L+4≤n-1 := by omega
  have Z:=Nat.mul_le_mul_right n H
  rw [Nat.add_mul] at Z
  have nv : n*(n-1)+n=n*n := by
    have E : n-1+1=n := by omega
    calc
      _ = n*(n-1)+n*1 := by rw [Nat.mul_one]
      _ = n*(n-1+1) := (Nat.mul_add _ _ _).symm
      _ = _ := by rw [E]
  change 16*K.length≤3*(n*n) at M
  have E : 16*L*n=4*(4*L*n) := by
    calc
      _=(4*4)*L*n := rfl
      _=_ := by ac_rfl
  rw [E,Nat.mul_comm (n-1) n] at Z
  have R: 0<n := by omega
  exact ⟨K,HK,by omega⟩

end Hypertree

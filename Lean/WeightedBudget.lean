module

public import Init

@[expose] public section

namespace Hypertree.Weighted

/-- Scaled local inequality on a nonisolated tight component.
    q is a common denominator for the (unordered) pair weights.
    a is the sum of their integer numerators. -/
theorem local_bound {d q t s a : Nat}
    (hd : 24 ≤ d) (ht : 2 ≤ t) (hs : s ≤ 2*t+1)
    (ha : a ≤ q*s) (hw : d*a ≤ (t+2)*(q*s)) (h₂ : t=2 → a=0) :
    4*((d*q)*s) + d*a ≤ 10*((d*q)*t) + 20*(q*t) := by
  let u := d*q
  change 4*(u*s) + d*a ≤ 10*(u*t) + 20*(q*t)
  have hds : d*a ≤ u*s := by
    simpa only [u, Nat.mul_assoc] using Nat.mul_le_mul_left d ha
  have hm : u*s ≤ 2*(u*t)+u := by
    have hh := Nat.mul_le_mul_left u hs
    simpa only [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm u 2] using hh
  by_cases ht2 : t=2
  · have hz := h₂ ht2
    subst t
    subst a
    have hs5 : s≤5 := by omega
    have hh := Nat.mul_le_mul_left u hs5
    simp only [Nat.mul_zero, Nat.add_zero] at *
    rw [Nat.mul_comm u 5] at hh
    rw [Nat.mul_comm u 2]
    omega
  by_cases hlarge : d≤4*t
  · have hh := Nat.mul_le_mul_right q (show 5*d≤20*t by omega)
    simp only [Nat.mul_assoc, Nat.mul_comm t q] at hh
    change 5*u≤20*(q*t) at hh
    omega
  by_cases ht3 : t=3
  · subst t
    have hs7 : s≤7 := by omega
    have hb7 := Nat.mul_le_mul_left u hs7
    rw [Nat.mul_comm u 7] at hb7
    have hwa : d*a ≤ 35*q := by
      calc
        d*a ≤ 5*(q*s) := hw
        _ ≤ 5*(q*7) := Nat.mul_le_mul_left 5 (Nat.mul_le_mul_left q hs7)
        _ = 35*q := by rw [Nat.mul_comm q 7, ← Nat.mul_assoc]
    have hh := Nat.mul_le_mul_right q hd
    change 24*q ≤ u at hh
    rw [Nat.mul_comm u 3]
    omega
  · have h3 : 3*(t+2)≤d := by omega
    have hx := Nat.mul_le_mul_right (q*s) h3
    have hc : 3*(d*a) ≤ u*s := by
      have hh := Nat.mul_le_mul_left 3 hw
      exact Nat.le_trans hh (by simpa only [u, Nat.mul_assoc] using hx)
    have h13 : 13*s≤30*t := by omega
    have hh := Nat.mul_le_mul_right u h13
    simp only [Nat.mul_assoc, Nat.mul_comm s u, Nat.mul_comm t u] at hh
    omega

/-- Scaled local inequality on a nonisolated tight component.
    q is a common denominator for the (unordered) pair weights.
    a is the sum of their integer numerators. -/
theorem local_ordered {d q t s a : Nat}
    (hd : 24 ≤ d) (ht : 2 ≤ t) (hs : s ≤ 4*t+2)
    (ha : a ≤ q*s) (hw : d*a ≤ (t+2)*(q*s)) (h₂ : t=2 → a=0) :
    4*((d*q)*s) + d*a ≤ 20*((d*q)*t) + 40*(q*t) := by
  let u := d*q
  change 4*(u*s) + d*a ≤ 20*(u*t) + 40*(q*t)
  have hds : d*a ≤ u*s := by
    simpa only [u, Nat.mul_assoc] using Nat.mul_le_mul_left d ha
  have hm : u*s ≤ 4*(u*t)+2*u := by
    have hh := Nat.mul_le_mul_left u hs
    simpa only [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm u 4, Nat.mul_comm u 2] using hh
  by_cases ht2 : t=2
  · have hz := h₂ ht2
    subst t
    subst a
    have hs5 : s≤10 := by omega
    have hh := Nat.mul_le_mul_left u hs5
    simp only [Nat.mul_zero, Nat.add_zero] at *
    rw [Nat.mul_comm u 10] at hh
    rw [Nat.mul_comm u 2]
    omega
  by_cases hlarge : d≤4*t
  · have hh := Nat.mul_le_mul_right q (show 10*d≤40*t by omega)
    simp only [Nat.mul_assoc, Nat.mul_comm t q] at hh
    change 10*u≤40*(q*t) at hh
    omega
  by_cases ht3 : t=3
  · subst t
    have hs7 : s≤14 := by omega
    have hb7 := Nat.mul_le_mul_left u hs7
    rw [Nat.mul_comm u 14] at hb7
    have hwa : d*a ≤ 70*q := by
      calc
        d*a ≤ 5*(q*s) := hw
        _ ≤ 5*(q*14) := Nat.mul_le_mul_left 5 (Nat.mul_le_mul_left q hs7)
        _ = 70*q := by rw [Nat.mul_comm q 14, ← Nat.mul_assoc]
    have hh := Nat.mul_le_mul_right q hd
    change 24*q ≤ u at hh
    rw [Nat.mul_comm u 3]
    omega
  · have h3 : 3*(t+2)≤d := by omega
    have hx := Nat.mul_le_mul_right (q*s) h3
    have hc : 3*(d*a) ≤ u*s := by
      have hh := Nat.mul_le_mul_left 3 hw
      exact Nat.le_trans hh (by simpa only [u, Nat.mul_assoc] using hx)
    have h13 : 13*s≤60*t := by omega
    have hh := Nat.mul_le_mul_right u h13
    simp only [Nat.mul_assoc, Nat.mul_comm s u, Nat.mul_comm t u] at hh
    omega

end Hypertree.Weighted

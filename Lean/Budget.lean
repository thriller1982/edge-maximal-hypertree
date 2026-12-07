module

public import Init

@[expose] public section

namespace Hypertree.Budget

/-- Local resource account; `a` counts pairs which start a three-window tight chain. -/
def Basic (t s a : Nat) : Prop :=
  2 ≤ t ∧ s ≤ 2*t+1 ∧ a ≤ s ∧
  (t=2 → a=0) ∧ (t=3 → a≤2)

theorem local9 {t s a : Nat} (h : Basic t s a) :
    18*s + 2*a ≤ 45*t := by
  obtain ⟨ht, hs, ha, h2, h3⟩ := h
  by_cases ht2 : t = 2
  · have := h2 ht2
    omega
  by_cases ht3 : t = 3
  · have := h3 ht3
    omega
  omega

theorem local15_of_slack {t s a : Nat}
    (hs : s ≤ 2*t) (ha : a ≤ s) : 6*s+a ≤ 15*t := by omega

theorem local15_large {t s a : Nat}
    (ht : 7 ≤ t) (hs : s ≤ 2*t+1) (ha : a ≤ s) :
    6*s+a ≤ 15*t := by omega

theorem finish9 {n pairs maxComplement s t a m : Nat}
    (h₀ : pairs ≤ s + maxComplement)
    (h₁ : 2*pairs ≤ 2*t + 2*a + n)
    (h₂ : 16*s + 2*t + 2*a ≤ 45*m) :
    16*(pairs-maxComplement)+2*pairs ≤ 45*m+n := by omega

theorem finish15 {n pairs maxComplement s t a m : Nat}
    (h₀ : pairs ≤ s + maxComplement)
    (h₁ : 2*pairs ≤ 2*t + 2*a + n)
    (h₂ : 5*s+t+a ≤ 15*m) :
    10*(pairs-maxComplement)+2*pairs ≤ 30*m+n := by omega

end Hypertree.Budget

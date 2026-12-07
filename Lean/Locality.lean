module

public import Model

@[expose] public section

namespace Hypertree

/-- Reachability among old triples under sharing a pair. The constructors only use
    valid triples of the old hypergraph. -/
inductive TightReach (H : List Triple) : Triple → Triple → Prop where
  | refl (x : Triple) : x ∈ H → TightReach H x x
  | step {x : Triple} {a b c d : Nat} :
      TightReach H x (canonical a b c) → Has H a b c → Has H b c d →
        TightReach H x (canonical b c d)

/-- A nonempty ordered chain of old windows ends in the same tight component. -/
theorem component_of_tail {H : List Triple} {z : Triple} {a b c : Nat}
    (rest : List Nat) (hr : TightReach H z (canonical a b c))
    (hv : validWindows H (a :: b :: c :: rest)) :
    ∃ p q, Has H p q ((a :: b :: c :: rest).getLast (by simp)) ∧
      TightReach H z (canonical p q ((a :: b :: c :: rest).getLast (by simp))) := by
  induction rest generalizing a b c with
  | nil =>
      exact ⟨a,b,hv.1,hr⟩
  | cons d t ih =>
      have h : Has H a b c ∧ validWindows H (b :: c :: d :: t) := hv
      have hbc : Has H b c d := h.2.1
      have h' := ih (TightReach.step hr h.1 hbc) h.2
      simpa only [List.getLast_cons_cons] using h'

theorem endpoint_locality {H : List Triple} {x a b c : Nat} (rest : List Nat)
    (h : validWindows H (a :: b :: c :: rest))
    (hEnd : (a :: b :: c :: rest).getLast (by simp) = x) :
    ∃ p q, Shadow H a b ∧ Has H p q x ∧
      TightReach H (canonical a b c) (canonical p q x) := by
  obtain ⟨p,q,hpq,hr⟩ := component_of_tail rest
    (TightReach.refl _ h.1.2) h
  rw [hEnd] at hpq hr
  exact ⟨p,q,⟨c,h.1⟩,hpq,hr⟩

theorem internal_shadow_pairs {H : List Triple} {p a b c q : Nat}
    (hL : Has H p a b) (hR : Has H b c q) :
    Shadow H a b ∧ Shadow H b c :=
  ⟨⟨p,has_rotate hL⟩,⟨q,hR⟩⟩

theorem canon_left_member {a b c u v w : Nat}
    (h : canonical a b c = (u,v,w)) : a = u ∨ a = v ∨ a = w := by
  unfold canonical at h
  have h₁ : min a (min b c) = u := congrArg Prod.fst h
  have h₂ : a + b + c - min a (min b c) - max a (max b c) = v :=
    congrArg (fun x : Triple => x.2.1) h
  have h₃ : max a (max b c) = w := congrArg (fun x : Triple => x.2.2) h
  by_cases hab : a ≤ b
  · by_cases hac : a ≤ c
    · left
      simpa only [Nat.min_eq_left (Nat.le_min.mpr ⟨hab,hac⟩)] using h₁
    · have hca : c ≤ a := by omega
      have hcb : c ≤ b := by omega
      right; left
      simp only [Nat.min_eq_right hcb, Nat.min_eq_right hca,
        Nat.max_eq_left hcb, Nat.max_eq_right hab] at h₂
      omega
  · have hba : b ≤ a := by omega
    by_cases hca : c ≤ a
    · right; right
      simpa only [Nat.max_eq_left (Nat.max_le.mpr ⟨hba,hca⟩)] using h₃
    · have hac : a ≤ c := by omega
      have hbc : b ≤ c := by omega
      right; left
      simp only [Nat.min_eq_left hbc, Nat.min_eq_right hba,
        Nat.max_eq_right hbc, Nat.max_eq_right hac] at h₂
      omega

theorem canon_middle_member {a b c u v w : Nat}
    (h : canonical a b c = (u,v,w)) : b = u ∨ b = v ∨ b = w :=
  canon_left_member ((canon_rotate a b c).symm.trans h)

theorem canon_right_member {a b c u v w : Nat}
    (h : canonical a b c = (u,v,w)) : c = u ∨ c = v ∨ c = w :=
  canon_left_member ((canon_rotate a b c).trans (canon_rotate b c a) |>.symm |>.trans h)

end Hypertree

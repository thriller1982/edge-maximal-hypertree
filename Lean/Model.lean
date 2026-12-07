import Init
namespace Hypertree

abbrev Triple := Nat × Nat × Nat

def canonical (a b c : Nat) : Triple :=
  let lo := min a (min b c)
  let hi := max a (max b c)
  (lo, a + b + c - lo - hi, hi)

def Distinct (a b c : Nat) : Prop := a ≠ b ∧ a ≠ c ∧ b ≠ c

def Has (H : List Triple) (a b c : Nat) : Prop :=
  Distinct a b c ∧ canonical a b c ∈ H

def windows : List Nat → List Triple
  | a :: b :: c :: t => canonical a b c :: windows (b :: c :: t)
  | _ => []

def validWindows (H : List Triple) : List Nat → Prop
  | a :: b :: c :: t => Has H a b c ∧ validWindows H (b :: c :: t)
  | _ => True

def Trail (H : List Triple) (s : List Nat) : Prop :=
  s.length ≥ 3 ∧ validWindows H s ∧ (windows s).Nodup

def Semicycle (H : List Triple) (a : Nat) (s : List Nat) : Prop :=
  Trail H (a :: (s ++ [a]))

def CycleFree (H : List Triple) : Prop := ∀ a s, ¬ Semicycle H a s

def ChainConnected (n : Nat) (H : List Triple) : Prop :=
  ∀ a b, a < n → b < n → a ≠ b →
    ∃ s, Trail H s ∧ s.head? ≠ s.getLast? ∧ a ∈ s ∧ b ∈ s ∧ ∀ v ∈ s, v < n

def WellFormed (n : Nat) (H : List Triple) : Prop :=
  H.Nodup ∧ ∀ e ∈ H, e.1 < e.2.1 ∧ e.2.1 < e.2.2 ∧ e.2.2 < n

def EdgeMaximal (n : Nat) (H : List Triple) : Prop :=
  WellFormed n H ∧ ChainConnected n H ∧ CycleFree H ∧
    ∀ a b c, a < b → b < c → c < n → (a,b,c) ∉ H →
      ∃ x s, Semicycle ((a,b,c) :: H) x s ∧ x < n ∧ ∀ v ∈ s, v < n

def SemicycleSaturated (n : Nat) (H : List Triple) : Prop :=
  WellFormed n H ∧ CycleFree H ∧
    ∀ a b c, a < b → b < c → c < n → (a,b,c) ∉ H →
      ∃ x s, Semicycle ((a,b,c) :: H) x s ∧ x < n ∧ ∀ v ∈ s, v < n

theorem EdgeMaximal.saturated {n:Nat} {H:List Triple} (h:EdgeMaximal n H) :
    SemicycleSaturated n H := ⟨h.1,h.2.2.1,h.2.2.2⟩

def Shadow (H : List Triple) (a b : Nat) : Prop := ∃ c, Has H a b c

theorem canon_rotate (a b c : Nat) : canonical a b c = canonical b c a := by
  unfold canonical
  simp only [Nat.min_comm a (min b c), Nat.max_comm a (max b c), ← Nat.min_assoc, ← Nat.max_assoc]
  congr 2 <;> omega

theorem canon_swap (a b c : Nat) : canonical a b c = canonical b a c := by
  unfold canonical
  simp only [← Nat.min_assoc, ← Nat.max_assoc, Nat.min_comm a b, Nat.max_comm a b]
  congr 2 <;> omega

theorem canon_sorted {a b c : Nat} (h₁ : a < b) (h₂ : b < c) :
    canonical a b c = (a,b,c) := by
  have hac : a ≤ c := by omega
  unfold canonical
  simp [Nat.min_eq_left (show b ≤ c by omega), Nat.min_eq_left (show a ≤ b by omega),
    Nat.max_eq_right (show b ≤ c by omega), Nat.max_eq_right hac]
  omega

theorem has_swap {H : List Triple} {a b c : Nat} (h : Has H a b c) :
    Has H b a c := by
  exact ⟨⟨Ne.symm h.1.1,h.1.2.2,h.1.2.1⟩, canon_swap a b c ▸ h.2⟩

theorem has_rotate {H : List Triple} {a b c : Nat} (h : Has H a b c) :
    Has H b c a := by
  exact ⟨⟨h.1.2.2,Ne.symm h.1.1,Ne.symm h.1.2.1⟩, canon_rotate a b c ▸ h.2⟩

theorem shadow_symm {H : List Triple} {a b : Nat} (h : Shadow H a b) : Shadow H b a :=
  match h with | ⟨c, hc⟩ => ⟨c, has_swap hc⟩

theorem three_windows_if_cycle {H : List Triple} {a : Nat} {s : List Nat}
    (h : Semicycle H a s) : 3 ≤ (windows (a :: s ++ [a])).length := by
  cases s with
  | nil => simp [Semicycle, Trail] at h
  | cons b t =>
    cases t with
    | nil =>
      have hv := h.2.1
      change Has H a b a ∧ True at hv
      exact False.elim (hv.1.1.2.1 rfl)
    | cons c t =>
      cases t with
      | nil =>
        have hn := h.2.2
        change (canonical a b c :: canonical b c a :: []).Nodup at hn
        rw [show canonical b c a = canonical a b c from (canon_rotate a b c).symm] at hn
        simp at hn
      | cons d t =>
        cases t <;> simp [windows]

theorem unique_pair_three_windows_obstruction {H : List Triple} {a b c d : Nat}
    (hb : Has H b c d) (hc : Has H c d a) : Shadow H b c ∧ Shadow H c a :=
  ⟨⟨d,hb⟩,⟨d,has_swap (has_rotate (has_rotate hc))⟩⟩

end Hypertree

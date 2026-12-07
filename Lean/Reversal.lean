module

public import Model

@[expose] public section

namespace Hypertree

theorem canon_rev (a b c : Nat) : canonical a b c = canonical c b a :=
  (canon_rotate a b c).trans (canon_swap b c a)

theorem has_rev {H : List Triple} {a b c : Nat} (h : Has H a b c) : Has H c b a :=
  has_swap (has_rotate h)

theorem windows_push (s : List Nat) (a b c : Nat) :
    windows (s ++ [a,b,c]) = windows (s ++ [a,b]) ++ [canonical a b c] := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      cases ys with
      | nil => rfl
      | cons z zs =>
        simpa only [List.cons_append, windows] using congrArg (List.cons (canonical x y z)) ih

theorem valid_push (H : List Triple) (s : List Nat) (a b c : Nat) :
    validWindows H (s++[a,b,c]) ↔ validWindows H (s++[a,b]) ∧ Has H a b c := by
  induction s with
  | nil => simp [validWindows]
  | cons x xs ih =>
    cases xs with
    | nil => simp [validWindows]
    | cons y ys =>
      cases ys with
      | nil => simp [validWindows, and_assoc]
      | cons z zs =>
        simp only [List.cons_append, validWindows] at *
        change (Has H x y z ∧ validWindows H (y :: z :: (zs ++ [a,b,c]))) ↔
          (Has H x y z ∧ validWindows H (y :: z :: (zs ++ [a,b]))) ∧ Has H a b c
        rw [ih, and_assoc]

theorem reverse_windows (s : List Nat) : windows s.reverse = (windows s).reverse := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      cases ys with
      | nil => rfl
      | cons z zs =>
        simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
        change windows (zs.reverse ++ [z,y,x]) =
          (windows (x :: y :: z :: zs)).reverse
        rw [windows_push, ← canon_rev]
        have h : windows (zs.reverse ++ [z,y]) = (windows (y :: z :: zs)).reverse := by
          simpa only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append] using ih
        rw [h]
        simp only [windows, List.reverse_cons]

theorem reverse_valid {H : List Triple} {s : List Nat} (h : validWindows H s) :
    validWindows H s.reverse := by
  induction s with
  | nil => exact True.intro
  | cons x xs ih =>
    cases xs with
    | nil => exact True.intro
    | cons y ys =>
      cases ys with
      | nil => exact True.intro
      | cons z zs =>
        have ht := ih h.2
        have ht' : validWindows H (zs.reverse ++ [z,y]) := by
          simpa only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append] using ht
        simpa only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append] using
          (valid_push H zs.reverse z y x).2 ⟨ht',has_rev h.1⟩

theorem reverse_semicycle {H : List Triple} {a : Nat} {s : List Nat}
    (h : Semicycle H a s) : Semicycle H a s.reverse := by
  have hEq : (a :: (s ++ [a])).reverse = (a :: (s.reverse ++ [a])) := by
    simp [List.reverse_cons, List.reverse_append]
  have hl := h.1
  have hv := reverse_valid h.2.1
  rw [hEq] at hv
  refine ⟨by simpa [List.length_reverse, List.length_append] using hl, hv, ?_⟩
  change (windows (a :: (s.reverse ++ [a]))).Nodup
  rw [← hEq, reverse_windows]
  have hh := List.pairwise_reverse.mpr h.2.2
  exact hh.imp (fun hne => Ne.symm hne)

end Hypertree

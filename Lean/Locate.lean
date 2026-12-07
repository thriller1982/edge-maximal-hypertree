module

public import Reversal
public import Locality

@[expose] public section

namespace Hypertree

def AtHead (e : Triple) (s : List Nat) : Prop :=
  ∃ a b c t, s = a :: b :: c :: t ∧ canonical a b c = e

def AtTail (e : Triple) (s : List Nat) : Prop :=
  ∃ a b c t, s = t ++ [a,b,c] ∧ canonical a b c = e

theorem old_has_of_ne {H : List Triple} {e : Triple} {a b c : Nat}
    (h : Has (e :: H) a b c) (hne : canonical a b c ≠ e) :
    Has H a b c := ⟨h.1, (List.mem_cons.mp h.2).resolve_left hne⟩

theorem all_old {H : List Triple} {e : Triple} {s : List Nat}
    (hv : validWindows (e :: H) s) (hm : e ∉ windows s) :
    validWindows H s := by
  induction s with
  | nil => trivial
  | cons a t ih =>
    cases t with
    | nil => trivial
    | cons b t =>
      cases t with
      | nil => trivial
      | cons c t =>
        have hs : e ≠ canonical a b c ∧ e ∉ windows (b :: c :: t) := by
          simpa only [windows, List.mem_cons, not_or] using hm
        exact ⟨old_has_of_ne hv.1 (Ne.symm hs.1), ih hv.2 hs.2⟩

theorem locate_new {H : List Triple} {e : Triple}
    (forbid : ∀ p a b c q, canonical a b c = e → Distinct a b c →
      Has H p a b → Has H b c q → False)
    {s : List Nat} (hv : validWindows (e :: H) s) (hn : (windows s).Nodup) :
    AtHead e s ∨ AtTail e s ∨ validWindows H s := by
  induction s with
  | nil => exact Or.inr (Or.inr True.intro)
  | cons p l ih =>
    cases l with
    | nil => exact Or.inr (Or.inr True.intro)
    | cons a l =>
      cases l with
      | nil => exact Or.inr (Or.inr True.intro)
      | cons b l =>
        by_cases hf : canonical p a b = e
        · exact Or.inl ⟨p,a,b,l,rfl,hf⟩
        have hold : Has H p a b := old_has_of_ne hv.1 hf
        obtain hhead | htail | hvalid := ih hv.2 (List.nodup_cons.mp hn).2
        · obtain ⟨a',b',c,ls,heq,he⟩ := hhead
          cases heq
          cases ls with
          | nil => exact Or.inr (Or.inl ⟨a,b,c,[p],rfl,he⟩)
          | cons q t =>
            have hnew : Has (e :: H) b c q := hv.2.2.1
            have hneq : canonical b c q ≠ e := by
              intro heq
              have hh : canonical a b c ∉ canonical b c q :: windows (c :: q :: t) :=
                (List.nodup_cons.mp ((List.nodup_cons.mp hn).2)).1
              apply hh
              exact List.mem_cons.mpr (Or.inl (he.trans heq.symm))
            exact False.elim (forbid p a b c q he hv.2.1.1 hold (old_has_of_ne hnew hneq))
        · obtain ⟨a',b',c,ls,heq,he⟩ := htail
          exact Or.inr (Or.inl ⟨a',b',c,p::ls,congrArg (List.cons p) heq,he⟩)
        · exact Or.inr (Or.inr ⟨hold,hvalid⟩)

theorem atTail_reverse {e : Triple} {s : List Nat} (h : AtTail e s) :
    AtHead e s.reverse := by
  obtain ⟨a,b,c,t,rfl,he⟩ := h
  exact ⟨c,b,a,t.reverse,by simp [List.reverse_append],(canon_rev a b c).symm.trans he⟩

theorem new_or_reversed_head {H : List Triple} {e : Triple} {x : Nat} {s : List Nat}
    (free : CycleFree H)
    (forbid : ∀ p a b c q, canonical a b c = e → Distinct a b c → Has H p a b → Has H b c q → False)
    (cyc : Semicycle (e :: H) x s) :
    ∃ t, Semicycle (e::H) x t ∧ AtHead e (x :: (t ++ [x])) := by
  obtain hh | ht | ho := locate_new forbid cyc.2.1 cyc.2.2
  · exact ⟨s,cyc,hh⟩
  · have hh := atTail_reverse ht
    have hh' : AtHead e (x :: (s.reverse ++ [x])) := by
      simpa [List.reverse_cons, List.reverse_append] using hh
    exact ⟨s.reverse,reverse_semicycle cyc,hh'⟩
  · exact False.elim (free x s ⟨cyc.1,ho,cyc.2.2⟩)

end Hypertree

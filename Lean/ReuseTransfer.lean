module

public import ReuseRoles
public import FreePair

@[expose] public section

namespace Hypertree.Portal.Reuse

def stateWindows (code:Nat→Nat→Nat→Nat) : List Nat→List Nat
  | a::b::c::t => code a b c :: stateWindows code (b::c::t)
  | _ => []

def roleWord (code:Nat→Nat→Nat→Nat) (s:List Nat) : List Nat :=
  Roles (stateWindows code s)

theorem state_windows_length (code:Nat→Nat→Nat→Nat) (s:List Nat) :
    (stateWindows code s).length=(windows s).length := by
  induction s with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t =>
      cases t with
      | nil => rfl
      | cons c t => simp only [stateWindows,windows,List.length_cons,ih]

structure Aligned (H:List Triple) (code : Nat→Nat→Nat→Nat) (tag:Nat→Nat) : Prop where
  windowRole : ∀ a b c, Has H a b c → code a b c < totalStates ∧
    firstTags[code a b c]! = tag a ∧ lastTags[code a b c]! = tag c
  guardedStep : ∀ a b c d, Has H a b c → Has H b c d →
    canonical a b c ≠ canonical b c d → code b c d ∈ next[code a b c]!
structure Transfer (H:List Triple) (code : Nat→Nat→Nat→Nat) (tag:Nat→Nat) extends Aligned H code tag : Prop where
  noEKE : ∀ a b c d e, Trail H [a,b,c,d,e] → roleWord code [a,b,c,d,e]=[2,3,2] → a≠e
  noPBBBP : ∀ a b c d e f g, Trail H [a,b,c,d,e,f,g] →
    roleWord code [a,b,c,d,e,f,g]=[1,0,0,0,1] → a≠g

theorem code_valid {H:List Triple} {code : Nat→Nat→Nat→Nat} {tag:Nat→Nat}
    (C:Aligned H code tag) {s:List Nat} (h:validWindows H s) (nd:(windows s).Nodup) :
    AllValid (stateWindows code s) := by
  induction s with
  | nil => trivial
  | cons a t ih =>
    cases t with
    | nil => trivial
    | cons b t =>
      cases t with
      | nil => trivial
      | cons c t =>
        cases t with
        | nil => exact (C.windowRole a b c h.1).1
        | cons d t =>
          have hn:canonical a b c≠canonical b c d := by
            intro he
            exact (List.nodup_cons.mp nd).1 (List.mem_cons.mpr (Or.inl he))
          exact ⟨(C.windowRole a b c h.1).1,
            C.guardedStep a b c d h.1 h.2.1 hn,ih h.2 (List.nodup_cons.mp nd).2⟩

theorem first_role {H:List Triple} {code : Nat→Nat→Nat→Nat} {tag:Nat→Nat}
    (C:Aligned H code tag) {s:List Nat} (hs:Trail H s) :
    (firstTags[(stateWindows code s).head? |>.getD 0]!)=(s.head?.map tag).getD 0 := by
  cases s with
  | nil => have h:=hs.1; simp at h
  | cons a t =>
    cases t with
    | nil => have h:=hs.1; simp at h
    | cons b t =>
      cases t with
      | nil => have h:=hs.1; simp at h
      | cons c t =>
        exact (C.windowRole a b c hs.2.1.1).2.1

theorem last_role {H:List Triple} {code : Nat→Nat→Nat→Nat} {tag:Nat→Nat}
    (C:Aligned H code tag) {s:List Nat} (hs:Trail H s) :
    (lastTags[(stateWindows code s).getLast? |>.getD 0]!)=(s.getLast?.map tag).getD 0 := by
  induction s with
  | nil => have h:=hs.1; simp at h
  | cons a t ih =>
    cases t with
    | nil => have h:=hs.1; simp at h
    | cons b t =>
      cases t with
      | nil => have h:=hs.1; simp at h
      | cons c t =>
        cases t with
        | nil => exact (C.windowRole a b c hs.2.1.1).2.2
        | cons d t =>
          have ht : Trail H (b::c::d::t) :=
            ⟨by simp,hs.2.1.2,(List.nodup_cons.mp hs.2.2).2⟩
          simpa only [stateWindows,List.getLast?_cons_cons] using ih ht

-- Return a list split with exactly n successors; used for lengths five/seven.
theorem list_len_closed5 {x:Nat} {s:List Nat} (h:s.length=3) :
    ∃ b c d, x::(s++[x])=[x,b,c,d,x] := by
  cases s with
  | nil => simp at h
  | cons b s =>
    cases s with
    | nil => simp at h
    | cons c s =>
      cases s with
      | nil => simp at h
      | cons d s =>
        cases s with
        | nil => exact ⟨b,c,d,rfl⟩
        | cons e s => simp at h

theorem list_len_closed7 {x:Nat} {s:List Nat} (h:s.length=5) :
    ∃ b c d e f, x::(s++[x])=[x,b,c,d,e,f,x] := by
  cases s with
  | nil => simp at h
  | cons b s =>
    cases s with
    | nil => simp at h
    | cons c s =>
      cases s with
      | nil => simp at h
      | cons d s =>
        cases s with
        | nil => simp at h
        | cons e s =>
          cases s with
          | nil => simp at h
          | cons f s =>
            cases s with
            | nil => exact ⟨b,c,d,e,f,rfl⟩
            | cons g s => simp at h

theorem transfer_cycleFree {H:List Triple} {code : Nat→Nat→Nat→Nat} {tag:Nat→Nat}
    (C:Transfer H code tag) : CycleFree H := by
  intro a s hh
  let full:=a::(s++[a])
  let w:=stateWindows code full
  have htr : Trail H full := hh
  have hc := code_valid C.toAligned htr.2.1 htr.2.2
  have hf := first_role C.toAligned htr
  have hl := last_role C.toAligned htr
  have h1 : firstTags[w.head? |>.getD 0]! = tag a := hf
  have h2 : lastTags[w.getLast? |>.getD 0]! = tag a := by
    have hx : full.getLast?=some a := by
      unfold full
      rw [←List.cons_append,List.getLast?_concat]
    simpa [w,hx] using hl
  have hlen : 3≤w.length := (state_windows_length code full).symm ▸ three_windows_if_cycle hh
  have hd := route_danger hc (h1.trans h2.symm) hlen
  change roleWord code full=[2,3,2] ∨ roleWord code full=[1,0,0,0,1] at hd
  have ls : (roleWord code full).length=s.length := by
    unfold roleWord Roles
    rw [List.length_map,state_windows_length,length_windows]
    simp [full]
  obtain he|he:=hd
  · have hx : s.length=3 := by rw [←ls,he];rfl
    obtain ⟨b,c,d,heq⟩ := list_len_closed5 (x:=a) hx
    exact (C.noEKE a b c d a (heq ▸ htr) (heq ▸ he)) rfl
  · have hx : s.length=5 := by rw [←ls,he];rfl
    obtain ⟨b,c,d,e,f,heq⟩ := list_len_closed7 (x:=a) hx
    exact (C.noPBBBP a b c d e f a (heq ▸ htr) (heq ▸ he)) rfl

end Hypertree.Portal.Reuse

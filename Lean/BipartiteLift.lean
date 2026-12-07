module

public import CloseTrail
public import PortNetwork

@[expose] public section

namespace Hypertree

def AtCenter (v a b c:Nat) := a=v ∨ b=v ∨ c=v
def BipartiteEdge (v:Nat) (L:Nat→Bool) (a b c:Nat) :=
    (a=v ∧ L b≠L c) ∨ (b=v ∧ L a≠L c) ∨ (c=v ∧ L a≠L b)

theorem double_center_impossible {H:List Triple} {v a b c d:Nat}
    (_h:Has H a b c) (_h':Has H b c d) (ne:canonical a b c≠canonical b c d)
    (e:a=v) (e':d=v) : False := by
  have q:a=d := e.trans e'.symm
  exact ne (q ▸ canon_rotate a b c)

theorem center_six_impossible {H:List Triple} {v a b c d e f:Nat}
    (h:Has H a b c) (h1:Has H b c d) (h2:Has H c d e) (h3:Has H d e f)
    (C0:AtCenter v a b c) (C1:AtCenter v b c d)
    (C2:AtCenter v c d e) (C3:AtCenter v d e f)
    (N0:canonical a b c≠canonical b c d)
    (N1:canonical b c d≠canonical c d e)
    (N2:canonical c d e≠canonical d e f) : False := by
  obtain ⟨A,B,C⟩:=h.1
  obtain ⟨D,E,F⟩:=h1.1
  obtain ⟨_,G,I⟩:=h2.1
  obtain ⟨_,J,K⟩:=h3.1
  rcases C0 with aa|bb|cc
  · rcases C1 with bb|cc|dd
    · exact A (aa.trans bb.symm)
    · exact B (aa.trans cc.symm)
    · exact double_center_impossible h h1 N0 aa dd
  · rcases C2 with cc|dd|ee
    · exact C (bb.trans cc.symm)
    · exact E (bb.trans dd.symm)
    · exact double_center_impossible h1 h2 N1 bb ee
  · rcases C3 with dd|ee|ff
    · exact F (cc.trans dd.symm)
    · exact G (cc.trans ee.symm)
    · exact double_center_impossible h2 h3 N2 cc ff

theorem all_center_short {H:List Triple} {v:Nat}
    (h:∀ a b c,Has H a b c→AtCenter v a b c) {s:List Nat}
    (t:Trail H s) : s.length≤5 := by
  match s with
  | []|[_]|[_,_]|[_,_,_]|[_,_,_,_]|[_,_,_,_,_] => simp
  | a::b::c::d::e::f::tail =>
    obtain ⟨h0,h1,h2,h3,_⟩ := t.2.1
    have nd := t.2.2
    change (canonical a b c::canonical b c d::canonical c d e::canonical d e f::_).Nodup at nd
    have N0 := (List.nodup_cons.mp nd).1
    have N1 := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1
    have N2 := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2).1
    exact False.elim (center_six_impossible h0 h1 h2 h3 (h _ _ _ h0) (h _ _ _ h1) (h _ _ _ h2) (h _ _ _ h3)
      (fun z=>N0 (List.mem_cons.mpr (Or.inl z)))
      (fun z=>N1 (List.mem_cons.mpr (Or.inl z)))
      (fun z=>N2 (List.mem_cons.mpr (Or.inl z))))

theorem bip_center {v:Nat} {L:Nat→Bool} {a b c:Nat}
    (H:BipartiteEdge v L a b c) : AtCenter v a b c := by
  rcases H with ⟨a,_⟩|⟨b,_⟩|⟨c,_⟩
  · exact Or.inl a
  · exact Or.inr (Or.inl b)
  · exact Or.inr (Or.inr c)

theorem no_bip_triangle {B C D:Bool} (h:B≠C) (h1:C≠D) (h2:D≠B) : False := by
  cases B <;> cases C <;> cases D <;> simp_all

theorem cycleFree_bipartite_lift {H:List Triple} {v:Nat} {L:Nat→Bool}
    (h:∀ a b c,Has H a b c→BipartiteEdge v L a b c) :
    CycleFree H := by
  intro x s hs
  have ub := all_center_short (fun a b c he=>bip_center (h a b c he)) hs
  have lb := three_windows_if_cycle hs
  rw [length_windows] at lb
  have eq : s.length=3 := by simp at ub lb; omega
  obtain ⟨a,b,c,W⟩:=Hypertree.Portal.list_len_closed5 (x:=x) eq
  have T : Trail H [x,a,b,c,x] := W ▸ hs
  obtain ⟨h0,h1,h2,_⟩:=T.2.1
  have nd := T.2.2
  change (canonical x a b::canonical a b c::canonical b c x::[]).Nodup at nd
  have ne0 : canonical x a b≠canonical a b c :=
    fun e=>(List.nodup_cons.mp nd).1 (List.mem_cons.mpr (Or.inl e))
  have ne1 : canonical a b c≠canonical b c x :=
    fun e=>(List.nodup_cons.mp (List.nodup_cons.mp nd).2).1 (List.mem_cons.mpr (Or.inl e))
  have U0 := h _ _ _ h0
  have U1 := h _ _ _ h1
  have U2 := h _ _ _ h2
  rcases U1 with ⟨A,_⟩|⟨B,G1⟩|⟨C,_⟩
  · rcases U2 with ⟨B,_⟩|⟨C,_⟩|⟨X,_⟩
    · exact h1.1.1 (A.trans B.symm)
    · exact h1.1.2.1 (A.trans C.symm)
    · exact double_center_impossible h1 h2 ne1 A X
  · have G0 : L x≠L a := by
      rcases U0 with ⟨X,_⟩|⟨A,_⟩|⟨_,ha⟩
      · exact False.elim (h0.1.2.1 (X.trans B.symm))
      · exact False.elim (h0.1.2.2 (A.trans B.symm))
      · exact ha
    have G2 : L c≠L x := by
      rcases U2 with ⟨_,he⟩|⟨C,_⟩|⟨X,_⟩
      · exact he
      · exact False.elim (h2.1.1 (B.trans C.symm))
      · exact False.elim (h2.1.2.1 (B.trans X.symm))
    exact no_bip_triangle G0 G1 G2
  · rcases U0 with ⟨X,_⟩|⟨A,_⟩|⟨B,_⟩
    · exact double_center_impossible h0 h1 ne0 X C
    · exact h1.1.2.1 (A.trans C.symm)
    · exact h1.1.2.2 (B.trans C.symm)

end Hypertree

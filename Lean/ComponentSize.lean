module

public import Components

@[expose] public section

namespace Hypertree
open GraphCount

theorem length_le_mem {α : Type} [BEq α] [LawfulBEq α]
    (L K : List α) (nd : L.Nodup) (sub : ∀ a∈L, a∈K) : L.length≤K.length := by
  induction L generalizing K with
  | nil => simp
  | cons a l ih =>
    obtain ⟨hn,hl⟩ := List.nodup_cons.mp nd
    have ha := sub a (List.mem_cons_self)
    have htail := ih (K.erase a) hl (by
      intro x hx
      apply (List.mem_erase_of_ne (show x≠a from fun he=>hn (he ▸ hx))).2
      exact sub x (List.mem_cons_of_mem a hx))
    rw [List.length_erase_of_mem ha] at htail
    have hk := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

def PairInside (a b : Nat) (e : Triple) : Prop :=
  a≠b ∧ VertexOf a e ∧ VertexOf b e

def coversBy (U : List Triple) (vs : List Nat) (ks : List (Nat × Nat)) : Prop :=
  vs.length≤U.length+2 ∧ ks.length≤4*U.length+2 ∧
    (∀ e∈U, ∀ x, VertexOf x e → x∈vs) ∧
    (∀ e∈U, ∀ x y, PairInside x y e → (x,y)∈ks)

theorem singleton_covers (e : Triple) :
    ∃ vs ks, coversBy [e] vs ks := by
  rcases e with ⟨a,b,c⟩
  refine ⟨[a,b,c],[(a,b),(b,a),(a,c),(c,a),(b,c),(c,b)],by simp,by simp,?_,?_⟩
  · intro e he x hx
    have he' : e=(a,b,c) := by simpa using he
    subst e
    simpa [VertexOf] using hx
  · intro e he x y hh
    have he' : e=(a,b,c) := by simpa using he
    subst e
    obtain ⟨hne,hx,hy⟩ := hh
    simp only [VertexOf] at hx hy
    obtain hx|hx|hx := hx <;> obtain hy|hy|hy := hy <;> subst x <;> subst y <;> simp_all

theorem covers_add {H U : List Triple} {e f : Triple} {vs : List Nat} {ks : List (Nat×Nat)}
    (cov : coversBy U vs ks) (he:e∈U) (adj:Adj H e f) :
    ∃ vs' ks', coversBy (f::U) vs' ks' := by
  obtain ⟨hn,a,b,c,d,h1,h2,heq,hfq⟩ := adj
  have hbV := cov.2.2.1 e he b (vertex_of_canon_mid heq)
  have hcV := cov.2.2.1 e he c (vertex_of_canon_right heq)
  have hbc := cov.2.2.2 e he b c ⟨h1.1.2.2,vertex_of_canon_mid heq,vertex_of_canon_right heq⟩
  have hcb := cov.2.2.2 e he c b ⟨Ne.symm h1.1.2.2,vertex_of_canon_right heq,vertex_of_canon_mid heq⟩
  refine ⟨d::vs,[(b,d),(d,b),(c,d),(d,c)]++ks,?_,?_,?_,?_⟩
  · simp only [List.length_cons]
    have h := cov.1
    omega
  · simp only [List.length_cons,List.length_append,List.length_nil]
    have h := cov.2.1
    omega
  · intro g hg x hx
    obtain rfl | hU := List.mem_cons.mp hg
    · obtain hh | hh | hh := vertex_exhausts h2.1 hfq hx
      · exact List.mem_cons_of_mem d (hh.symm ▸ hbV)
      · exact List.mem_cons_of_mem d (hh.symm ▸ hcV)
      · exact List.mem_cons.mpr (Or.inl hh)
    · exact List.mem_cons_of_mem d (cov.2.2.1 g hU x hx)
  · intro g hg x y hh
    obtain hr | hU := List.mem_cons.mp hg
    · subst g
      obtain ⟨hne,hx,hy⟩ := hh
      obtain hh | hh | hh := vertex_exhausts h2.1 hfq hx <;>
        obtain hh' | hh' | hh' := vertex_exhausts h2.1 hfq hy <;> subst x <;> subst y <;>
        simp_all
    · exact List.mem_append.mpr (Or.inr (cov.2.2.2 g hU x y hh))

theorem component_covers {H : List Triple} {z : Triple} (nd : H.Nodup) (hz:z∈H) :
    ∃ vs ks, coversBy (comp H z) vs ks := by
  let P : List Triple → Prop := fun U => ∃ vs ks, coversBy U vs ks
  have hb : P [z] := singleton_covers z
  have step : ∀ U, ∀ a∈U, ∀ b∈comp H z, b∉U → Adj H a b → P U → P (b::U) := by
    intro U a ha b _ _ adj h
    obtain ⟨vs,ks,cov⟩ := h
    exact covers_add cov ha adj
  obtain ⟨U,hUn,heq,vs,ks,cov⟩ := component_grow hz nd P hb step
  have hlen : U.length ≤ (comp H z).length := length_le_mem U _ hUn (fun a ha=>(heq a).1 ha)
  refine ⟨vs,ks,by have h:=cov.1; omega,by have h:=cov.2.1; omega,?_,?_⟩
  · intro e he x hx
    exact cov.2.2.1 e ((heq e).2 he) x hx
  · intro e he x y hp
    exact cov.2.2.2 e ((heq e).2 he) x y hp

end Hypertree

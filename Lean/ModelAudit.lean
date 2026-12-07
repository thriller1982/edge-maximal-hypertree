module

public import Main

@[expose] public section

namespace Hypertree

/-- Literal set membership for three distinct sequence entries.
    The sorted triple e represents the three-element set of its coordinates. -/
def LiteralHas (H:List Triple) (a b c:Nat) : Prop :=
  Distinct a b c ∧ ∃ e∈H, VertexOf a e ∧ VertexOf b e ∧ VertexOf c e

theorem has_iff_literal {H:List Triple} {n a b c:Nat} (wf:WellFormed n H) :
    Has H a b c ↔ LiteralHas H a b c := by
  constructor
  · intro hh
    exact ⟨hh.1,canonical a b c,hh.2,vertex_of_canon_left rfl,
      vertex_of_canon_mid rfl,vertex_of_canon_right rfl⟩
  · rintro ⟨hd,e,he,ha,hb,hc⟩
    rcases e with ⟨u,v,w⟩
    have ⟨huv,hvw,_⟩ := wf.2 _ he
    have hsort : canonical u v w=(u,v,w) := canon_sorted huv hvw
    refine ⟨hd,?_⟩
    obtain ⟨hab,hac,hbc⟩ := hd
    simp only [VertexOf] at ha hb hc
    obtain h|h|h:=ha <;> subst a <;> obtain h|h|h:=hb <;> subst b <;>
      obtain h|h|h:=hc <;> subst c <;>
      try omega
    · simpa only [hsort] using he
    · rw [canon_swap u w v, canon_rotate w u v]
      simpa only [hsort] using he
    · rw [canon_swap v u w]
      simpa only [hsort] using he
    · rw [←canon_rotate u v w]
      simpa only [hsort] using he
    · rw [canon_rotate w u v]
      simpa only [hsort] using he
    · rw [canon_rev w v u]
      simpa only [hsort] using he

theorem has_vertices_bounded {H:List Triple} {n a b c:Nat}
    (wf:WellFormed n H) (h:Has H a b c) : a<n ∧ b<n ∧ c<n := by
  obtain ⟨_,e,he,ha,hb,hc⟩ := (has_iff_literal wf).1 h
  obtain ⟨hu,hv,hw⟩ := wf.2 _ he
  simp only [VertexOf] at ha hb hc
  omega

theorem trail_all_vertices_bounded {H:List Triple} {n:Nat} {t:List Nat}
    (wf:WellFormed n H) (ht:Trail H t) :
    ∀ x∈t, x<n := by
  induction t with
  | nil =>
    intro x hx
    cases hx
  | cons a l ih =>
    cases l with
    | nil => have h:=ht.1; simp at h
    | cons b l =>
      cases l with
      | nil => have h:=ht.1; simp at h
      | cons c l =>
        have habc := has_vertices_bounded wf ht.2.1.1
        intro x hx
        obtain rfl | hx := List.mem_cons.mp hx
        · exact habc.1
        cases l with
        | nil =>
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
          obtain rfl | rfl := hx
          · exact habc.2.1
          · exact habc.2.2
        | cons d t =>
          have hh : Trail H (b::c::d::t) := by
            exact ⟨by simp,ht.2.1.2,(List.nodup_cons.mp ht.2.2).2⟩
          exact ih hh x hx

theorem semicycle_bounds_automatic {H:List Triple} {n x:Nat} {s:List Nat}
    (wf:WellFormed n H) (h:Semicycle H x s) :
    x<n ∧ ∀ v∈s,v<n := by
  have h' := trail_all_vertices_bounded wf h
  exact ⟨h' x (List.mem_cons_self),fun v hv=>h' v (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl hv)))⟩

theorem validWindows_mono {H K:List Triple} {s:List Nat}
    (h:validWindows H s) (sub:∀ e∈H,e∈K) : validWindows K s := by
  induction s with
  | nil => trivial
  | cons a l ih =>
    cases l with
    | nil => trivial
    | cons b l =>
      cases l with
      | nil => trivial
      | cons c l =>
        exact ⟨has_sub h.1 sub,ih h.2⟩

theorem chainConnected_monotone {H K:List Triple} {n:Nat}
    (h:ChainConnected n H) (sub:∀ e∈H,e∈K) : ChainConnected n K := by
  intro a b ha hb hn
  obtain ⟨s,ht,rest⟩ := h a b ha hb hn
  exact ⟨s,⟨ht.1,validWindows_mono ht.2.1 sub,ht.2.2⟩,rest⟩

end Hypertree

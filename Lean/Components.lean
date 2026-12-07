module

public import WedgeGraph

@[expose] public section

namespace Hypertree

theorem reach_start {H : List Triple} {x y : Triple} (h:TightReach H x y) : x∈H := by
  induction h with
  | refl h => exact h
  | step _ _ _ ih => exact ih

theorem reach_end {H : List Triple} {x y : Triple} (h:TightReach H x y) : y∈H := by
  cases h with
  | refl h => exact h
  | step _ _ h => exact h.2

theorem reach_trans {H : List Triple} {x y z : Triple} (h:TightReach H x y) (h':TightReach H y z) :
    TightReach H x z := by
  induction h' with
  | refl _ => exact h
  | step _ h1 h2 ih => exact TightReach.step ih h1 h2

theorem adj_reach {H : List Triple} {x y : Triple} (h:Adj H x y) : TightReach H x y := by
  obtain ⟨_,a,b,c,d,h1,h2,he,hf⟩ := h
  subst x
  subst y
  exact TightReach.step (.refl _ h1.2) h1 h2

theorem reach_symm {H : List Triple} {x y : Triple} (h:TightReach H x y) : TightReach H y x := by
  induction h with
  | refl he => exact .refl _ he
  | @step a b c d h h1 h2 ih =>
    have h' : TightReach H (canonical d c b) (canonical c b a) :=
      TightReach.step (.refl _ (has_rev h2).2) (has_rev h2) (has_rev h1)
    rw [←canon_rev b c d,←canon_rev a b c] at h'
    exact reach_trans h' ih

noncomputable def comp (H : List Triple) (z : Triple) : List Triple :=
  H.filter (fun e=>@decide (TightReach H z e) (Classical.propDecidable _))

theorem mem_comp {H : List Triple} {z e : Triple} : e∈comp H z ↔ TightReach H z e := by
  classical
  unfold comp
  rw [List.mem_filter]
  constructor
  · intro hh
    exact of_decide_eq_true hh.2
  · intro hh
    exact ⟨reach_end hh,decide_eq_true hh⟩

theorem comp_closed {H : List Triple} {z a b : Triple} (ha:a∈comp H z) (r:TightReach H a b) :
    b∈comp H z :=
  mem_comp.mpr (reach_trans (mem_comp.mp ha) r)

/-- If the root is in a proper subset of the component, some adjacent edge leaves it. -/
theorem reach_crossing {H C U : List Triple} {x y : Triple}
    (closed : ∀ a∈C, ∀ b, TightReach H a b → b∈C)
    (sub : ∀ a∈U, a∈C)
    (hx:x∈U) (hy:y∉U) (h:TightReach H x y) :
    ∃ a∈U, ∃ b∈C, b∉U ∧ Adj H a b := by
  classical
  induction h with
  | refl _ => exact False.elim (hy hx)
  | @step a b c d prev h1 h2 ih =>
    by_cases hm : canonical a b c ∈ U
    · have hneq : canonical a b c ≠ canonical b c d := fun he=>hy (he ▸ hm)
      have adj : Adj H (canonical a b c) (canonical b c d) := ⟨hneq,a,b,c,d,h1,h2,rfl,rfl⟩
      exact ⟨canonical a b c,hm,canonical b c d,
        closed _ (sub _ hm) _ (adj_reach adj),hy,adj⟩
    · exact ih hm

/-- Induct on an ordering in which every added triple touches the covered list. -/
theorem component_grow {H : List Triple} {z : Triple} (hz:z∈H) (Huniq : H.Nodup)
    (P : List Triple → Prop) (base : P [z])
    (step : ∀ U, ∀ a∈U, ∀ b∈comp H z, b∉U → Adj H a b → P U → P (b::U)) :
    ∃ U, U.Nodup ∧ (∀ a, a∈U ↔ a∈comp H z) ∧ P U := by
  classical
  let C := comp H z
  have hnd : C.Nodup → [z].Nodup := fun _ => by simp
  have grow (fuel : Nat) : ∀ U missing : List Triple,
      U.Nodup → P U → z∈U → (∀ a∈U, a∈C) → missing.Nodup →
      (∀ a, a∈missing ↔ a∈C ∧ a∉U) → missing.length ≤ fuel →
      ∃ V, V.Nodup ∧ (∀ a, a∈V ↔ a∈C) ∧ P V := by
    induction fuel with
    | zero =>
      intro U missing un hu hseed hsub mn hm hf
      refine ⟨U,un,?_,hu⟩
      intro a
      constructor
      · exact hsub a
      · intro h
        by_cases hau : a∈U
        · exact hau
        · have hmiss := (hm a).2 ⟨h,hau⟩
          have he : missing=[] := by cases missing <;> simp_all
          simp [he] at hmiss
    | succ fuel ih =>
      intro U missing un hu hseed hsub mn hm hf
      by_cases he:missing=[]
      · refine ⟨U,un,?_,hu⟩
        intro a
        constructor
        · exact hsub a
        · intro h
          by_cases hau : a∈U
          · exact hau
          · have hmiss := (hm a).2 ⟨h,hau⟩
            simp [he] at hmiss
      · have hhead : missing.head he∈missing := List.head_mem he
        obtain ⟨hc,hnu⟩ := (hm _).1 hhead
        obtain ⟨a,ha,b,hb,hbU,hadj⟩ := reach_crossing (fun a ha b r=>comp_closed ha r)
          hsub hseed hnu (mem_comp.mp hc)
        have hmb : b∈missing := (hm b).2 ⟨hb,hbU⟩
        apply ih (b::U) (missing.erase b)
        · exact List.nodup_cons.mpr ⟨hbU,un⟩
        · exact step U a ha b hb hbU hadj hu
        · exact List.mem_cons_of_mem _ hseed
        · intro a ha
          obtain rfl | hx := List.mem_cons.mp ha
          · exact hb
          · exact hsub a hx
        · exact mn.erase _
        · intro a
          rw [mn.mem_erase_iff,hm,List.mem_cons]
          constructor
          · rintro ⟨hne,hc,hn⟩
            exact ⟨hc,fun h=>Or.elim h hne hn⟩
          · rintro ⟨hc,hn⟩
            exact ⟨fun he=>hn (Or.inl he), hc, fun he=>hn (Or.inr he)⟩
        · rw [List.length_erase_of_mem hmb]
          omega
  have zn : z∈C := mem_comp.mpr (.refl _ hz)
  have hndC : C.Nodup ↔ (comp H z).Nodup := Iff.rfl
  let missing := C.filter fun a => a != z
  have hnH : H.Nodup → missing.Nodup := fun h => (h.filter _).filter _
  -- Dedup is only needed for the input hypergraph, supplied by the caller.
  exact grow missing.length [z] missing (hnd (hndC.mpr (Huniq.filter _))) base (by simp)
    (by
      intro a ha
      have h : a=z := by simpa using ha
      exact h.symm ▸ zn)
    (hnH Huniq) (by intro a; simp [missing]) (by omega)

end Hypertree

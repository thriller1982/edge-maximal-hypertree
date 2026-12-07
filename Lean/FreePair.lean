module

public import StarExtension

@[expose] public section

namespace Hypertree

theorem prefix_valid {H:List Triple} (s t:List Nat) (h:validWindows H (s++t)) :
    validWindows H s := by
  have hv := reverse_valid h
  rw [List.reverse_append] at hv
  have hv' := reverse_valid (valid_suffix t.reverse s.reverse hv)
  simpa using hv'

theorem windows_prefix_nodup (s t:List Nat) (h:(windows (s++t)).Nodup) :
    (windows s).Nodup := by
  have h1 := (List.pairwise_reverse.mpr h).imp (fun hne => Ne.symm hne)
  rw [←reverse_windows,List.reverse_append] at h1
  have h2 := windows_suffix_nodup t.reverse s.reverse h1
  rw [reverse_windows] at h2
  have h3 := List.pairwise_reverse.mp h2
  exact h3.imp (fun hne=>Ne.symm hne)

theorem vertex_mem_of_window {H:List Triple} {s:List Nat} (hv:validWindows H s)
    {e:Triple} (he:e∈windows s) {x:Nat} (hx:VertexOf x e) : x∈s := by
  obtain ⟨p,a,b,c,q,hs,hcanon⟩ := split_window he
  rw [hs] at hv ⊢
  have h := valid_suffix p (a::b::c::q) hv
  apply List.mem_append.mpr
  right
  simp only [List.mem_cons]
  have hx' := vertex_exhausts h.1.1 hcanon hx
  exact hx'.elim Or.inl (fun hh=>Or.inr (hh.elim Or.inl (fun h=>Or.inr (Or.inl h))))

theorem has_window_mem {H:List Triple} {s:List Nat} (hv:validWindows H s) :
    ∀ e∈windows s, e∈H := by
  induction s with
  | nil => simp [windows]
  | cons a t ih =>
    cases t with
    | nil => simp [windows]
    | cons b t =>
      cases t with
      | nil => simp [windows]
      | cons c t =>
        intro e he
        obtain rfl|ht:=List.mem_cons.mp he
        · exact hv.1.2
        · exact ih hv.2 e ht

theorem trail_vertices_nodup {H:List Triple} {s:List Nat} (hfree:CycleFree H)
    (h:Trail H s) : s.Nodup := by
  induction s with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t =>
      cases t with
      | nil => have hh:=h.1; simp at hh
      | cons c t =>
        have hv := h.2.1
        have hn := h.2.2
        have hd : Distinct a b c := hv.1.1
        cases t with
        | nil => simp [List.nodup_cons,hd.1,hd.2.1,hd.2.2]
        | cons d tail =>
          have ht : Trail H (b::c::d::tail) :=
            ⟨by simp,hv.2,(List.nodup_cons.mp hn).2⟩
          refine List.nodup_cons.mpr ⟨?_,ih ht⟩
          intro ha
          obtain ⟨p,q,he⟩ := List.mem_iff_append.mp ha
          cases p with
          | nil =>
            change b::_ = a::_ at he
            exact hd.1 (List.cons.inj he).1.symm
          | cons x p =>
            cases p with
            | nil =>
              have hbc := (List.cons.inj ((List.cons.inj he).2)).1
              exact hd.2.1 hbc.symm
            | cons y p =>
              have heq : (a::b::c::d::tail)= (a::((x::y::p)++[a]))++q := by
                rw [←List.cons_append,List.cons_append]
                exact congrArg (List.cons a) (he.trans (by simp [List.append_assoc]))
              have hv' := prefix_valid (a::((x::y::p)++[a])) q (heq ▸ hv)
              have hn' := windows_prefix_nodup (a::((x::y::p)++[a])) q (heq ▸ hn)
              exact hfree a (x::y::p) ⟨by simp,hv',hn'⟩

theorem length_windows (s:List Nat) : (windows s).length=s.length-2 := by
  induction s with
  | nil => simp [windows]
  | cons a t ih =>
    cases t with
    | nil => simp [windows]
    | cons b t =>
      cases t with
      | nil => simp [windows]
      | cons c t =>
        change (windows (b::c::t)).length+1=(a::b::c::t).length-2
        simp only [List.length_cons] at ih ⊢
        omega

theorem exists_longest_trail {H:List Triple} {n:Nat} (wf:WellFormed n H) (hne:H≠[]) :
    ∃ s, Trail H s ∧ ∀ t, Trail H t → t.length ≤ s.length := by
  classical
  let e := H.head hne
  have he:e∈H:=List.head_mem hne
  obtain ⟨ha,hb,hc⟩ := wf.2 e he
  have hh : Trail H [e.1,e.2.1,e.2.2] := by
    refine ⟨by simp,⟨⟨⟨by omega,by omega,by omega⟩,?_⟩,True.intro⟩,by simp [windows]⟩
    rw [canon_sorted ha hb]
    exact he
  have bound : ∀ s, Trail H s → s.length ≤ H.length+2 := by
    intro s hs
    have hw := length_le_mem (windows s) H hs.2.2 (has_window_mem hs.2.1)
    rw [length_windows] at hw
    omega
  have find (m:Nat) : (∃ s,Trail H s ∧ s.length≤m) →
      ∃ s, Trail H s ∧ s.length≤m ∧ ∀ t, Trail H t → t.length≤m → t.length≤s.length := by
    induction m with
    | zero =>
      rintro ⟨s,hs,hl⟩
      exact ⟨s,hs,hl,by intro t _ ht; omega⟩
    | succ m ih =>
      intro hh
      by_cases he : ∃ s,Trail H s ∧ s.length=m+1
      · obtain ⟨s,hs,hl⟩ := he
        exact ⟨s,hs,by omega,by intro t _ ht; omega⟩
      · obtain ⟨s,hs,hl⟩ := hh
        have hl' : s.length≤m := by
          have ne : s.length ≠ m+1 := fun h=>he ⟨s,hs,h⟩
          omega
        obtain ⟨u,hu,hu',hmax⟩ := ih ⟨s,hs,hl'⟩
        refine ⟨u,hu,by omega,?_⟩
        intro t ht hlen
        have ne : t.length≠m+1 := fun h=>he ⟨t,ht,h⟩
        exact hmax t ht (by omega)
  obtain ⟨s,hs,_,hmax⟩ := find (H.length+2) ⟨_,hh,bound _ hh⟩
  exact ⟨s,hs,fun t ht=>hmax t ht (bound t ht)⟩

theorem exists_free_pair {H:List Triple} {n:Nat} (wf:WellFormed n H)
    (free:CycleFree H) (hne:H≠[]) :
    ∃ a b c, Has H a b c ∧ ∀ d, Has H a b d → canonical a b d=canonical a b c := by
  obtain ⟨s,hs,hmax⟩ := exists_longest_trail wf hne
  have hV := trail_vertices_nodup free hs
  cases s with
  | nil => have hl:=hs.1; simp at hl
  | cons a t =>
    cases t with
    | nil => have hl:=hs.1; simp at hl
    | cons b t =>
      cases t with
      | nil => have hl:=hs.1; simp at hl
      | cons c t =>
        refine ⟨a,b,c,hs.2.1.1,?_⟩
        intro d hd
        classical
        by_cases he:canonical a b d=canonical a b c
        · exact he
        refine False.elim ?_
        have hv : Has H d a b := has_rotate (has_rotate hd)
        have need : canonical d a b ∉ windows (a::b::c::t) := by
          intro h
          obtain he'|ht:=List.mem_cons.mp h
          · apply he
            exact (canon_rotate d a b).symm.trans he'
          · have hm := vertex_mem_of_window hs.2.1.2 ht (vertex_of_canon_mid rfl)
            exact (List.nodup_cons.mp hV).1 hm
        have htrail : Trail H (d::a::b::c::t) :=
          ⟨by simp,⟨hv,hs.2.1⟩,List.nodup_cons.mpr ⟨need,hs.2.2⟩⟩
        have hcontra := hmax _ htrail
        simp at hcontra
        omega

theorem cycleFree_of_subset {H K:List Triple} (h:CycleFree H) (sub:∀ a∈K,a∈H) :
    CycleFree K := by
  intro a s hs
  exact h a s ⟨hs.1,validWindows_mono hs.2.1 sub,hs.2.2⟩

/-- An Init-only shadow bound, sufficient also when the underlying vertex set
    is much larger than the number of distinct pairs in the subgraph. -/
theorem cycleFree_size_le_pairs {H:List Triple} {n:Nat}
    (wf:WellFormed n H) (free:CycleFree H) :
    H.length≤(pairSupport (List.range n) H).length := by
  classical
  have step (k:Nat) : ∀ H:List Triple, H.length≤k → WellFormed n H → CycleFree H →
      H.length≤(pairSupport (List.range n) H).length := by
    induction k with
    | zero => intro H hh _ _; omega
    | succ k ih =>
      intro H hlen wf free
      by_cases hn : H=[]
      · simp [hn]
      · obtain ⟨a,b,c,hc,hu⟩:=exists_free_pair wf free hn
        let e:=canonical a b c
        let J:=H.erase e
        have hJ : ∀ d∈J,d∈H := fun d hh=>List.mem_of_mem_erase hh
        have nd:J.Nodup := wf.1.erase _
        have hJlen:J.length=H.length-1 := List.length_erase_of_mem hc.2
        have hJw:WellFormed n J := ⟨nd,fun d hd=>wf.2 d (hJ _ hd)⟩
        have hJc:CycleFree J := cycleFree_of_subset free hJ
        have hbound := ih J (by omega) hJw hJc
        have hnot : ¬Shadow J a b := by
          rintro ⟨d,hd⟩
          have heq:=hu d (has_sub hd hJ)
          exact wf.1.not_mem_erase (heq ▸ hd.2)
        let L:=List.range n
        let F:=pairSupport L J
        let G:=pairSupport L H
        have hax:=has_vertices_bounded wf hc
        have hG : (a,b)∈G := mem_pairSupport.mpr
          ⟨List.mem_range.mpr hax.1,List.mem_range.mpr hax.2.1,⟨c,hc⟩⟩
        have hnx : (a,b)∉F := fun he=>hnot (mem_pairSupport.mp he).2.2
        have hFn : F.Nodup := (nodup_pairDomain L (List.nodup_range (n := n))).filter _
        have hsub : ∀ p∈(a,b)::F,p∈G := by
          intro p hp
          obtain rfl|hp:=List.mem_cons.mp hp
          · exact hG
          · obtain ⟨x,y⟩ := p
            obtain ⟨hx,hy,d,hd⟩ := mem_pairSupport.mp hp
            exact mem_pairSupport.mpr ⟨hx,hy,d,has_sub hd hJ⟩
        have hplus := length_le_mem ((a,b)::F) G (List.nodup_cons.mpr ⟨hnx,hFn⟩) hsub
        have hnpos := List.length_pos_of_mem hc.2
        change J.length≤F.length at hbound
        change F.length+1≤G.length at hplus
        change H.length≤G.length
        omega
  exact step H.length H (by omega) wf free

end Hypertree

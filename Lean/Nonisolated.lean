module

public import Wedge

@[expose] public section

namespace Hypertree

def Adj (H : List Triple) (e f : Triple) : Prop :=
  e ≠ f ∧ ∃ a b c d, Has H a b c ∧ Has H b c d ∧ canonical a b c = e ∧ canonical b c d = f

def NonIsoShadow (H : List Triple) (a b : Nat) : Prop :=
  ∃ c f, Has H a b c ∧ Adj H (canonical a b c) f

theorem adj_rev {H : List Triple} {e f : Triple} (h : Adj H e f) : Adj H f e := by
  obtain ⟨hne,a,b,c,d,h₁,h₂,he,hf⟩ := h
  exact ⟨Ne.symm hne,d,c,b,a,has_rev h₂,has_rev h₁,(canon_rev b c d).symm.trans hf,
    (canon_rev a b c).symm.trans he⟩

theorem no_noniso_swap {H : List Triple} {a b : Nat} (h : ¬NonIsoShadow H a b) :
    ¬NonIsoShadow H b a := by
  intro hh
  obtain ⟨c,f,hb,hc⟩ := hh
  exact h ⟨c,f,has_swap hb,canon_swap b a c ▸ hc⟩

theorem get_new_mem {H : List Triple} {e : Triple} {x : Nat} {s : List Nat}
    (free : CycleFree H) (cyc : Semicycle (e::H) x s) :
    e ∈ windows (x :: (s ++ [x])) := by
  classical
  by_cases h : e ∈ windows (x :: (s ++ [x]))
  · exact h
  · exact False.elim (free x s ⟨cyc.1, all_old cyc.2.1 h, cyc.2.2⟩)

theorem split_window {e : Triple} {s : List Nat} (hm : e ∈ windows s) :
    ∃ p a b c q, s = p ++ (a::b::c::q) ∧ canonical a b c = e := by
  induction s with
  | nil => cases hm
  | cons a l ih =>
    cases l with
    | nil => cases hm
    | cons b l =>
      cases l with
      | nil => cases hm
      | cons c l =>
        have hm' : e = canonical a b c ∨ e ∈ windows (b::c::l) := List.mem_cons.mp hm
        obtain h | h := hm'
        · exact ⟨[],a,b,c,l,rfl,h.symm⟩
        · obtain ⟨p,a',b',c',q,h₁,h₂⟩ := ih h
          exact ⟨a::p,a',b',c',q,congrArg (List.cons a) h₁,h₂⟩

theorem valid_suffix {H : List Triple} (p s : List Nat) (h : validWindows H (p++s)) :
    validWindows H s := by
  induction p with
  | nil => exact h
  | cons a p ih =>
    apply ih
    simp only [List.cons_append] at h
    generalize hu : p++s = u at *
    cases u with
    | nil => trivial
    | cons b t =>
      cases t with
      | nil => trivial
      | cons c t => exact h.2

theorem windows_suffix_nodup (p s : List Nat) (h : (windows (p++s)).Nodup) :
    (windows s).Nodup := by
  induction p with
  | nil => exact h
  | cons a p ih =>
    apply ih
    simp only [List.cons_append] at h
    generalize hu : p++s = u at *
    cases u with
    | nil => simp [windows]
    | cons b t =>
      cases t with
      | nil => simp [windows]
      | cons c t =>
        exact (List.nodup_cons.mp h).2

theorem two_after_new {H : List Triple} {e : Triple} {a b c d f : Nat} {t : List Nat}
    (he : canonical a b c = e)
    (hv : validWindows (e :: H) (a::b::c::d::f::t))
    (hn : (windows (a::b::c::d::f::t)).Nodup) : NonIsoShadow H b c := by
  have hnd := (List.nodup_cons.mp hn)
  have hneq : canonical b c d ≠ canonical c d f := by
    intro h
    apply (List.nodup_cons.mp hnd.2).1
    exact List.mem_cons.mpr (Or.inl h)
  have hb : Has H b c d := old_has_of_ne hv.2.1 (by
    intro hh
    exact hnd.1 (List.mem_cons.mpr (Or.inl (he.trans hh.symm))))
  have hc : Has H c d f := old_has_of_ne hv.2.2.1 (by
    intro hh
    exact hnd.1 (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl (he.trans hh.symm))))))
  exact ⟨d,canonical c d f,hb, hneq,b,c,d,f,hb,hc,rfl,rfl⟩

theorem before_new_at_most_one {H : List Triple} {e : Triple} {a b c : Nat}
    (p q : List Nat) (he : canonical a b c = e)
    (hv : validWindows (e :: H) (p++(a::b::c::q)))
    (hn : (windows (p++(a::b::c::q))).Nodup) (hna : ¬NonIsoShadow H a b) :
    p.length ≤ 1 := by
  have hv' := reverse_valid hv
  have hn' := (List.pairwise_reverse.mpr hn).imp (fun hne => Ne.symm hne)
  rw [← reverse_windows] at hn'
  have hEq : (p ++ (a::b::c::q)).reverse = q.reverse ++ (c::b::a::p.reverse) := by
    simp [List.reverse_append, List.reverse_cons, List.append_assoc]
  rw [hEq] at hv' hn'
  have hv'' := valid_suffix q.reverse _ hv'
  have hn'' := windows_suffix_nodup q.reverse _ hn'
  generalize hr : p.reverse = pr at *
  have hh : p.length = pr.length := by rw [←hr,List.length_reverse]
  rw [hh]
  cases pr with
  | nil => simp
  | cons d t =>
    cases t with
    | nil => simp
    | cons f t =>
      exact False.elim (no_noniso_swap hna (two_after_new ((canon_rev a b c).symm.trans he) hv'' hn''))

theorem new_edge_meets_nonisolated {H : List Triple} {e : Triple} {x : Nat} {s : List Nat}
    (free : CycleFree H) (cyc : Semicycle (e::H) x s) :
    ∃ a b, VertexOf a e ∧ VertexOf b e ∧ NonIsoShadow H a b := by
  classical
  by_cases hex : ∃ a b, VertexOf a e ∧ VertexOf b e ∧ NonIsoShadow H a b
  · exact hex
  refine False.elim ?_
  have absent (a b : Nat) (ha : VertexOf a e) (hb : VertexOf b e) :
      ¬ NonIsoShadow H a b := fun hh => hex ⟨a,b,ha,hb,hh⟩
  obtain ⟨p,a,b,c,q,he,hc⟩ := split_window (get_new_mem free cyc)
  have hna := absent a b (vertex_of_canon_left hc) (vertex_of_canon_mid hc)
  have hnb := absent b c (vertex_of_canon_mid hc) (vertex_of_canon_right hc)
  have hv := cyc.2.1
  have hn := cyc.2.2
  have hm : 3 ≤ (windows (x :: (s ++ [x]))).length := three_windows_if_cycle cyc
  rw [he] at hv hn hm
  have hpl := before_new_at_most_one p q hc hv hn hna
  have hql : q.length ≤ 1 := by
    cases q with
    | nil => simp
    | cons d q =>
      cases q with
      | nil => simp
      | cons f q =>
        exact False.elim (hnb (two_after_new hc (valid_suffix p _ hv) (windows_suffix_nodup p _ hn)))
  cases p with
  | nil =>
    cases q with
    | nil => simp [windows] at hm
    | cons d t =>
      have h : t=[] := by
        cases t with
        | nil => rfl
        | cons u t => simp at hql
      subst t
      simp [windows] at hm
  | cons p ps =>
    have hps : ps=[] := by
      cases ps with
      | nil => rfl
      | cons u t => simp at hpl
    subst ps
    have hp : p=x := by
      have hhead := congrArg List.head? he
      simpa using hhead.symm
    cases q with
    | nil => simp [windows] at hm
    | cons q qs =>
      have hqs : qs=[] := by
        cases qs with
        | nil => rfl
        | cons u t => simp at hql
      subst qs
      have hq : q=x := by
        have hlast := congrArg List.getLast? he
        change (x::(s ++ [x])).getLast? = (p::a::b::c::q::[]).getLast? at hlast
        rw [← List.cons_append, List.getLast?_concat] at hlast
        simpa [List.getLast?] using hlast.symm
      have hqp : q=p := hq.trans hp.symm
      rw [hqp] at hv hn
      change Has (e::H) p a b ∧ Has (e::H) a b c ∧ Has (e::H) b c p ∧ True at hv
      change [canonical p a b, canonical a b c, canonical b c p].Nodup at hn
      have h1 := (List.nodup_cons.mp hn).1
      have h2 := (List.nodup_cons.mp (List.nodup_cons.mp hn).2).1
      have hnL : canonical p a b ≠ e := by
        intro h
        exact h1 (List.mem_cons.mpr (Or.inl (h.trans hc.symm)))
      have hnR : canonical b c p ≠ e := by
        intro h
        exact h2 (List.mem_cons.mpr (Or.inl (hc.trans h.symm)))
      have hne : canonical p a b ≠ canonical b c p :=
        fun h => h1 (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl h))))
      have hl := old_has_of_ne hv.1 hnL
      have hr := old_has_of_ne hv.2.2.1 hnR
      apply hna
      refine ⟨p,canonical b c p,has_rotate hl, ?_⟩
      rw [← canon_rotate p a b]
      exact ⟨hne,a,p,b,c,has_swap hl,has_rotate (has_rotate hr),
        (canon_swap p a b).symm,
        ((canon_rotate b c p).trans (canon_rotate c p b)).symm⟩

def NonIsoComplementTriangle (H : List Triple) (a b c : Nat) : Prop :=
  Distinct a b c ∧ ¬NonIsoShadow H a b ∧ ¬NonIsoShadow H a c ∧ ¬NonIsoShadow H b c

theorem shadow_triangle_is_edge {H : List Triple} {n a b c : Nat}
    (hMax : SemicycleSaturated n H)
    (ha:a<n) (hb:b<n) (hc:c<n) (ht : NonIsoComplementTriangle H a b c) :
    Has H a b c := by
  classical
  obtain ⟨hd,hab,hac,hbc⟩ := ht
  obtain ⟨u,v,w,he,huv,hvw,hwn⟩ := canon_gives_sorted hd ha hb hc
  by_cases hm : (u,v,w) ∈ H
  · exact ⟨hd,he.symm ▸ hm⟩
  obtain ⟨x,s,hcyc,_,_⟩ := hMax.2.2 u v w huv hvw hwn hm
  obtain ⟨p,q,hp,hq,hn⟩ := new_edge_meets_nonisolated hMax.2.1 hcyc
  obtain ⟨r,f,hh,hh'⟩ := hn
  have hn : NonIsoShadow H p q := ⟨r,f,hh,hh'⟩
  obtain h | h | h := vertex_exhausts hd he hp <;> subst p <;>
    obtain h | h | h := vertex_exhausts hd he hq <;> subst q
  · exact False.elim (hh.1.1 rfl)
  · exact False.elim (hab hn)
  · exact False.elim (hac hn)
  · exact False.elim (no_noniso_swap hab hn)
  · exact False.elim (hh.1.1 rfl)
  · exact False.elim (hbc hn)
  · exact False.elim (no_noniso_swap hac hn)
  · exact False.elim (no_noniso_swap hbc hn)
  · exact False.elim (hh.1.1 rfl)

theorem shadow_complement_unique_triangle {H : List Triple} {n a b c d : Nat}
    (hMax : SemicycleSaturated n H)
    (ha:a<n) (hb:b<n) (hc:c<n) (hd:d<n)
    (ht : NonIsoComplementTriangle H a b c) (hu : NonIsoComplementTriangle H a b d) :
    c=d := by
  classical
  have h1 := shadow_triangle_is_edge hMax ha hb hc ht
  have h2 := shadow_triangle_is_edge hMax ha hb hd hu
  by_cases h : canonical a b c = canonical a b d
  · have hx := vertex_exhausts h2.1 rfl (vertex_of_canon_right h)
    rcases hx with hh | hh | hh
    · exact False.elim (h1.1.2.1 hh.symm)
    · exact False.elim (h1.1.2.2 hh.symm)
    · exact hh
  · have hAdj : Adj H (canonical a b c) (canonical a b d) :=
      ⟨h,c,a,b,d,has_rotate (has_rotate h1),h2,
        ((canon_rotate a b c).trans (canon_rotate b c a)).symm,rfl⟩
    exact False.elim (ht.2.1 ⟨c,canonical a b d,h1,hAdj⟩)

end Hypertree

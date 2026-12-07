module

public import Locate

@[expose] public section

namespace Hypertree

def VertexOf (x : Nat) (e : Triple) : Prop :=
  x = e.1 ∨ x = e.2.1 ∨ x = e.2.2

theorem vertex_of_canon_left {a b c : Nat} {e : Triple}
    (h : canonical a b c = e) : VertexOf a e := by
  rcases e with ⟨u,v,w⟩
  exact canon_left_member h

theorem vertex_of_canon_mid {a b c : Nat} {e : Triple}
    (h : canonical a b c = e) : VertexOf b e := by
  rcases e with ⟨u,v,w⟩
  exact canon_middle_member h

theorem vertex_of_canon_right {a b c : Nat} {e : Triple}
    (h : canonical a b c = e) : VertexOf c e := by
  rcases e with ⟨u,v,w⟩
  exact canon_right_member h

theorem vertex_exhausts {a b c x : Nat} {e : Triple}
    (hd : Distinct a b c) (he : canonical a b c = e) (hx : VertexOf x e) :
    x=a ∨ x=b ∨ x=c := by
  have ha := vertex_of_canon_left he
  have hb := vertex_of_canon_mid he
  have hc := vertex_of_canon_right he
  simp only [VertexOf] at hx ha hb hc
  obtain ⟨hab,hac,hbc⟩ := hd
  omega

theorem ban_internal_of_no_old_at {H : List Triple} {e : Triple} {x : Nat}
    (hx : VertexOf x e)
    (hno : ∀ y, VertexOf y e → ¬ Shadow H x y)
    {p a b c q : Nat} (he : canonical a b c = e)
    (hd : Distinct a b c) (hL : Has H p a b) (hR : Has H b c q) : False := by
  obtain ⟨h1,h2⟩ := internal_shadow_pairs hL hR
  obtain h | h | h := vertex_exhausts hd he hx
  · exact hno b (vertex_of_canon_mid he) (h ▸ h1 : Shadow H x b)
  · exact hno c (vertex_of_canon_right he) (h ▸ h2 : Shadow H x c)
  · exact hno b (vertex_of_canon_mid he) (h ▸ shadow_symm h2 : Shadow H x b)

theorem no_old_at_wedge_locality {H : List Triple} {e : Triple} {x y : Nat} {s : List Nat}
    (free : CycleFree H) (cycle : Semicycle (e :: H) y s) (hx : VertexOf x e)
    (hno : ∀ z, VertexOf z e → ¬ Shadow H x z) :
    ∃ a b c p q, canonical x a b = e ∧ Has H a b c ∧ Has H p q x ∧
      TightReach H (canonical a b c) (canonical p q x) ∧
      ∃ d f, Has H b c d ∧ Has H c d f ∧
        ([canonical a b c, canonical b c d, canonical c d f] : List Triple).Nodup := by
  have ban (p a b c q : Nat) (he : canonical a b c = e)
      (hd : Distinct a b c) (hl : Has H p a b) (hr : Has H b c q) : False :=
    ban_internal_of_no_old_at hx hno he hd hl hr
  obtain ⟨t,cyc,hh⟩ := new_or_reversed_head free ban cycle
  obtain ⟨u,a,b,r,he,hcanon⟩ := hh
  have hv := cyc.2.1
  have hn := cyc.2.2
  have hmin := three_windows_if_cycle cyc
  rw [he] at hv hn
  change 3 ≤ (windows (y :: (t ++ [y]))).length at hmin
  rw [he] at hmin
  cases r with
  | nil => simp [windows] at hmin
  | cons c r =>
    have huv : Has (e :: H) u a b := hv.1
    have hmem : e ∉ windows (a :: b :: c :: r) := by
      have hh := (List.nodup_cons.mp hn).1
      simpa only [hcanon] using hh
    have hold := all_old hv.2 hmem
    have hab : Shadow H a b := ⟨c,hold.1⟩
    obtain h | h | h := vertex_exhausts huv.1 hcanon hx
    · have hyu : y=u := by exact (List.cons.inj he).1
      have hend : (a :: b :: c :: r).getLast (by simp) = x := by
        have hxend : (y :: (t ++ [y])).getLast? = some y := by
          rw [← List.cons_append]
          exact List.getLast?_concat
        rw [he, List.getLast?_cons_cons] at hxend
        apply (List.getLast_eq_iff_getLast?_eq_some (by simp)).2
        simpa only [hyu, ← h] using hxend
      obtain ⟨p,q,_,hpq,hr⟩ := endpoint_locality r hold hend
      refine ⟨a,b,c,p,q,h ▸ hcanon,hold.1,hpq,hr,?_⟩
      cases r with
      | nil => simp [windows] at hmin
      | cons d r =>
        cases r with
        | nil =>
          have hdx : d=x := hend
          have hb : Shadow H x b := ⟨c,hdx ▸ has_rotate (has_rotate hold.2.1)⟩
          exact False.elim (hno b (vertex_of_canon_right hcanon) hb)
        | cons f r =>
          refine ⟨d,f,hold.2.1,hold.2.2.1,?_⟩
          have ht : (canonical a b c :: canonical b c d :: canonical c d f :: windows (d::f::r)).Nodup :=
            (List.nodup_cons.mp hn).2
          have h0 := List.nodup_cons.mp ht
          have h1 := List.nodup_cons.mp h0.2
          apply List.nodup_cons.mpr
          constructor
          · intro hm
            apply h0.1
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            exact List.mem_cons.mpr (hm.imp id (fun hh => List.mem_cons.mpr (Or.inl hh)))
          · apply List.nodup_cons.mpr
            constructor
            · intro hm
              apply h1.1
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              exact List.mem_cons.mpr (Or.inl hm)
            · simp
    · exact False.elim (hno b (vertex_of_canon_right hcanon) (h ▸ hab : Shadow H x b))
    · exact False.elim (hno a (vertex_of_canon_mid hcanon) (h ▸ shadow_symm hab : Shadow H x a))

theorem canon_gives_sorted {x a b n : Nat} (hd : Distinct x a b)
    (hx : x<n) (ha : a<n) (hb : b<n) :
    ∃ u v w, canonical x a b=(u,v,w) ∧ u<v ∧ v<w ∧ w<n := by
  obtain ⟨hxa,hxb,hab⟩ := hd
  by_cases xa : x<a
  · by_cases ab : a<b
    · exact ⟨x,a,b,canon_sorted xa ab,xa,ab,hb⟩
    · by_cases xb : x<b
      · have ba : b<a := by omega
        exact ⟨x,b,a,(canon_rev x a b |>.trans (canon_rotate b a x) |>.trans (canon_rotate a x b)).trans (canon_sorted xb ba),xb,ba,ha⟩
      · have bx : b<x := by omega
        exact ⟨b,x,a,((canon_rotate x a b).trans (canon_rotate a b x)).trans (canon_sorted bx xa),bx,xa,ha⟩
  · have ax : a<x := by omega
    by_cases xb : x<b
    · exact ⟨a,x,b,(canon_swap x a b).trans (canon_sorted ax xb),ax,xb,hb⟩
    · have bx : b<x := by omega
      by_cases ab : a<b
      · exact ⟨a,b,x,(canon_rotate x a b).trans (canon_sorted ab bx),ab,bx,hx⟩
      · have ba : b<a := by omega
        exact ⟨b,a,x,(canon_rev x a b).trans (canon_sorted ba ax),ba,ax,hx⟩

theorem wedge_of_edge_maximal_witness {H : List Triple} {n x a b : Nat}
    (hMax : SemicycleSaturated n H) (hd : Distinct x a b)
    (hx : x<n) (ha : a<n) (hb : b<n)
    (hxa : ¬ Shadow H x a) (hxb : ¬ Shadow H x b) :
    ∃ i j c p q d f, ((i=a ∧ j=b) ∨ (i=b ∧ j=a)) ∧ Has H i j c ∧
      Has H p q x ∧ TightReach H (canonical i j c) (canonical p q x) ∧
      Has H j c d ∧ Has H c d f ∧
      ([canonical i j c, canonical j c d, canonical c d f] : List Triple).Nodup := by
  obtain ⟨u,v,w,hcan,huv,hvw,hwn⟩ := canon_gives_sorted hd hx ha hb
  have hmiss : (u,v,w) ∉ H := by
    intro hh
    exact hxa ⟨b,hd,hcan.symm ▸ hh⟩
  obtain ⟨y,s,cyc,_,_⟩ := hMax.2.2 u v w huv hvw hwn hmiss
  have hno (z : Nat) (hz : VertexOf z (u,v,w)) : ¬ Shadow H x z := by
    obtain h | h | h := vertex_exhausts hd hcan hz
    · intro hsh
      obtain ⟨k,hk⟩ := hsh
      exact hk.1.1 h.symm
    · simpa only [h] using hxa
    · simpa only [h] using hxb
  obtain ⟨d,f,c,p,q,hxcan,hold,hend,hreach,k,l,hk,hl,hnd⟩ :=
    no_old_at_wedge_locality hMax.2.1 cyc (vertex_of_canon_left hcan) hno
  have hdv := vertex_exhausts hd hcan (vertex_of_canon_mid hxcan)
  have hfv := vertex_exhausts hd hcan (vertex_of_canon_right hxcan)
  have hdx : d≠x := by
    intro hh
    have hn := hno f (vertex_of_canon_right hxcan)
    exact hn ⟨c,hh ▸ hold⟩
  have hfx : f≠x := by
    intro hh
    have hn := hno d (vertex_of_canon_mid hxcan)
    exact hn ⟨c,hh ▸ has_swap hold⟩
  have hcase : (d=a ∧ f=b) ∨ (d=b ∧ f=a) := by
    have := hold.1.1
    omega
  obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ := hcase
  · exact ⟨_,_,c,p,q,k,l,Or.inl ⟨rfl,rfl⟩,hold,hend,hreach,hk,hl,hnd⟩
  · exact ⟨_,_,c,p,q,k,l,Or.inr ⟨rfl,rfl⟩,hold,hend,hreach,hk,hl,hnd⟩

theorem wedge_of_edge_maximal {H : List Triple} {n x a b : Nat}
    (hMax : SemicycleSaturated n H) (hd : Distinct x a b)
    (hx : x<n) (ha : a<n) (hb : b<n)
    (hxa : ¬ Shadow H x a) (hxb : ¬ Shadow H x b) :
    ∃ c p q, (Has H a b c ∨ Has H b a c) ∧ Has H p q x ∧
      (TightReach H (canonical a b c) (canonical p q x) ∨
       TightReach H (canonical b a c) (canonical p q x)) := by
  obtain ⟨i,j,c,p,q,d,f,hij,hh,hend,hreach,_⟩ :=
    wedge_of_edge_maximal_witness hMax hd hx ha hb hxa hxb
  obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ := hij
  · exact ⟨c,p,q,Or.inl hh,hend,Or.inl hreach⟩
  · exact ⟨c,p,q,Or.inr hh,hend,Or.inr hreach⟩

end Hypertree

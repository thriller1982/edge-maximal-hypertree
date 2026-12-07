module

public import PortHubs
public import CloseTrail

@[expose] public section

namespace Hypertree.Portal

def Contains (G:Geometry) (H:List Triple) := ∀ k t, Temp G k t → tripleCanon t∈H

def FullCross (G:Geometry) : Prop :=
  ∀ p∈G.ports,∀ q∈G.ports,p.s≠q.s→G.cell p.z q.w
def IncludesOwn (G:Geometry) : Prop :=
  ∀ p∈G.ports,G.cell p.z p.w

theorem temp_has {G:Geometry} {H:List Triple} (C:Contains G H) {k:Nat} {t:Triple}
    (h:Temp G k t) : Has H t.1 t.2.1 t.2.2 :=
   ⟨template_distinct h,C k t h⟩

theorem hub_center {G:Geometry} {H:List Triple} (C:Contains G H)
    {h:HInfo} (hh:h∈G.hubs) (f:Bool) :
    Has H (h.p f).q (h.x f) (h.x (!f)) := by
  have hA:=temp_has C (Temp.center h hh)
  have q: (h.p f).q=h.p0.q := (G.hub_port h hh f).2.2
  rw [q]
  cases f
  · exact hA
  · exact swap_has_tail hA

theorem hub_enter {G:Geometry} {H:List Triple} (C:Contains G H)
    {h:HInfo} (hh:h∈G.hubs) (f:Bool) :
    Has H (iface (h.p f)) (h.p f).q (h.x f) :=
  temp_has C (Temp.entrance h f hh)

theorem hub_fan {G:Geometry} {H:List Triple} (C:Contains G H)
    {h k:HInfo} (hh:h∈G.hubs) (hk:k∈G.hubs) (S:h.s=k.s) (E:h.id<k.id) (f g:Bool) :
    Has H (h.x f) (h.x (!f)) (k.x g) := by
  have M:=temp_has C (Temp.leaf h k g hh hk S E)
  cases f
  · exact M
  · exact has_swap M

theorem deck_full_cross {j r:Nat} (B:r≤deckWidth j*deckSize j) :
    FullCross (deckGeometry j r B) := by
  intro p hp q hq h
  obtain ⟨s,a,d,ha,ha',hd,rfl⟩:=mem_deck.mp hp
  obtain ⟨t,b,e,hb,hb',he,rfl⟩:=mem_deck.mp hq
  have ha'' := digit_lt hd
  have hb'' := digit_lt he
  exact Or.inl ⟨s,t,a-d,b+e,h,by omega,by omega,rfl,rfl⟩

theorem deck_includes_own {j r:Nat} (B:r≤deckWidth j*deckSize j) :
    IncludesOwn (deckGeometry j r B) := fun p hp=>Or.inr ⟨p,hp,rfl,rfl⟩

theorem backbone_has {G:Geometry} {H:List Triple} (C:Contains G H)
    {z w:Nat} (h:G.cell z w) : Has H G.apex z w := by
  obtain ⟨⟨s,hs⟩,⟨t,ht⟩⟩ := G.cell_tag z w h
  exact temp_has C (Temp.backbone s t h hs ht)

def bridgeInside (G:Geometry) (h k:HInfo) (f g:Bool) : List Nat :=
  let p:=h.p (!f)
  let q:=k.p g
  if h.s then
    [h.x (!f),p.q,p.z,p.w,G.apex,q.z,q.w,q.q]
  else
    [h.x (!f),p.q,p.w,p.z,G.apex,q.w,q.z,q.q]

/-- A composite route crossing from one old side to either orientation of
    a hub on the other side. -/
theorem cross_valid {G:Geometry} {H:List Triple}
    (C:Contains G H) (F:FullCross G) (O:IncludesOwn G)
    {h k:HInfo} (hh:h∈G.hubs) (hk:k∈G.hubs) (S:h.s≠k.s) (f g:Bool) :
    validWindows H (h.x f::bridgeInside G h k f g++[k.x g,k.x (!g)]) := by
  let p:=h.p (!f)
  let q:=k.p g
  have ph : p∈G.ports ∧ p.s=h.s ∧ p.q=h.p0.q := G.hub_port h hh (!f)
  have qh : q∈G.ports ∧ q.s=k.s ∧ q.q=k.p0.q := G.hub_port k hk g
  have hc0:=has_rev (hub_center C hh (!f))
  have hc1:=hub_center C hk g
  have hc0' : Has H (h.x f) (h.x (!f)) p.q := by
    simpa [p,Bool.not_not] using hc0
  have hE0 := has_rev (hub_enter C hh (!f))
  have hE1 := hub_enter C hk g
  have hP0 := temp_has C (Temp.port p ph.1)
  have hP1 := temp_has C (Temp.port q qh.1)
  have hB0 := backbone_has C (O p ph.1)
  have hB1 := backbone_has C (O q qh.1)
  have hSX : p.s≠q.s := by rw [ph.2.1,qh.2.1]; exact S
  cases hs : h.s with
  | false =>
    have bs : p.s=false := ph.2.1.trans hs
    have bt : q.s=true := by cases hq' : q.s <;> simp_all
    have X:=backbone_has C (F p ph.1 q qh.1 hSX)
    change validWindows H (h.x f::(if h.s then _ else _)++[k.x g,k.x (!g)])
    simp only [hs,Bool.false_eq_true,ite_false, List.cons_append,List.nil_append,validWindows]
    change Has H (h.x (!f)) p.q (iface p) at hE0
    change Has H (iface q) q.q (k.x g) at hE1
    simp only [iface,bs,bt,ite_false,ite_true,Bool.false_eq_true] at hE0 hE1
    exact ⟨hc0',hE0,has_rev hP0,has_rev hB0,has_swap X,
      swap_has_tail hB1,has_swap hP1,hE1,hc1,True.intro⟩
  | true =>
    have bs : p.s=true := ph.2.1.trans hs
    have bt : q.s=false := by cases hq' : q.s <;> simp_all
    have X:=backbone_has C (F q qh.1 p ph.1 (Ne.symm hSX))
    change validWindows H (h.x f::(if h.s then _ else _)++[k.x g,k.x (!g)])
    simp only [hs,ite_true,List.cons_append,List.nil_append,validWindows]
    change Has H (h.x (!f)) p.q (iface p) at hE0
    change Has H (iface q) q.q (k.x g) at hE1
    simp only [iface,bs,bt,ite_false,ite_true,Bool.false_eq_true] at hE0 hE1
    exact ⟨hc0',hE0,has_rotate (has_rotate hP0),has_rotate hB0,has_rotate (has_rotate X),
      hB1,hP1,hE1,hc1,True.intro⟩


theorem cross_nodup {G:Geometry} {h k:HInfo} (hh:h∈G.hubs) (hk:k∈G.hubs)
    (S:h.s≠k.s) (f g:Bool) :
    (h.x f::bridgeInside G h k f g++[k.x g,k.x (!g)]).Nodup := by
  let p:=h.p (!f)
  let q:=k.p g
  have hp := G.hub_port h hh (!f)
  have hq := G.hub_port k hk g
  obtain ⟨pz,pw,pq⟩ := G.port_tag p hp.1
  obtain ⟨qz,qw,qq⟩ := G.port_tag q hq.1
  have hpS : p.s=h.s := hp.2.1
  have hqS : q.s=k.s := hq.2.1
  rw [hpS] at pz pw pq
  rw [hqS] at qz qw qq
  have h0 := oldTag_of G h hh f
  have h1 := oldTag_of G h hh (!f)
  have h2 := oldTag_of G k hk g
  have h3 := oldTag_of G k hk (!g)
  have ha := G.apex_tag
  apply List.Pairwise.of_map (f:=G.tag) (S:=(·≠·))
  · intro a b ne he
    exact ne (congrArg G.tag he)
  · change ((h.x f::bridgeInside G h k f g++[k.x g,k.x (!g)]).map G.tag).Nodup
    unfold bridgeInside
    change ((h.x f::(if h.s then
      [h.x (!f),p.q,p.z,p.w,G.apex,q.z,q.w,q.q]
      else [h.x (!f),p.q,p.w,p.z,G.apex,q.w,q.z,q.q])++[k.x g,k.x (!g)]).map G.tag).Nodup
    cases e0:h.s <;> cases e1:k.s <;> try exact False.elim (S (e0.trans e1.symm))
    all_goals
      simp only [e0,Bool.false_eq_true,ite_false,ite_true,List.cons_append,List.nil_append,List.map_cons,
        List.map_nil,h0,h1,h2,h3,ha,pz,pw,pq,qz,qw,qq,e1]
      cases f <;> cases g <;> decide

theorem old_face_unique {G:Geometry} {h k:HInfo} (hh:h∈G.hubs) (hk:k∈G.hubs)
    {f g:Bool} (E:h.x f=k.x g) : h=k ∧ f=g := by
  have H1:=G.hubOwner h hh f
  have H2:=G.hubOwner k hk g
  have H:=G.id_unique h hh k hk (H1.symm.trans ((congrArg G.owner E).trans H2))
  subst k
  have T1:=oldTag_of G h hh f
  have T2:=oldTag_of G h hh g
  have T:=T1.symm.trans ((congrArg G.tag E).trans T2)
  exact ⟨rfl,by cases f <;> cases g <;> simp [ot,bit] at T ⊢ <;> omega⟩

theorem destination_other_old_missing {G:Geometry} {h k l:HInfo}
    (hh:h∈G.hubs) (hk:k∈G.hubs) (hl:l∈G.hubs) (S:h.s≠k.s)
    (same:k.s=l.s) (LT:k.id<l.id) (f g b:Bool) :
    l.x b∉(h.x f::bridgeInside G h k f g++[k.x g,k.x (!g)]) := by
  let p:=h.p (!f)
  let q:=k.p g
  have hp := G.hub_port h hh (!f)
  have hq := G.hub_port k hk g
  obtain ⟨pz,pw,pq⟩ := G.port_tag p hp.1
  obtain ⟨qz,qw,qq⟩ := G.port_tag q hq.1
  have T := oldTag_of G l hl b
  have TL : G.tag (l.x b)<4 := by rw [T]; cases l.s <;> cases b <;> decide
  have hb0 (f':Bool) : l.x b≠h.x f' := by
    intro E
    exact S ((congrArg HInfo.s (old_face_unique hl hh E).1).symm.trans same.symm)
  have hb1 (f':Bool) : l.x b≠k.x f' := by
    intro E
    have E':l.id=k.id := congrArg HInfo.id (old_face_unique hl hk E).1
    omega
  have boundZ (s:Bool): 4≤zt s := by cases s <;> decide
  have boundW (s:Bool): 4≤wt s := by cases s <;> decide
  have boundQ (s:Bool): 4≤qt s := by cases s <;> decide
  have neq : ∀ u, 4≤G.tag u → l.x b≠u := by
    intro u E eq
    rw [←eq] at E
    omega
  have E0 := neq p.z (pz.symm ▸ boundZ _)
  have E1 := neq p.w (pw.symm ▸ boundW _)
  have E2 := neq p.q (pq.symm ▸ boundQ _)
  have E3 := neq q.z (qz.symm ▸ boundZ _)
  have E4 := neq q.w (qw.symm ▸ boundW _)
  have E5 := neq q.q (qq.symm ▸ boundQ _)
  have E6 := neq G.apex (G.apex_tag.symm ▸ (by decide : 4≤6))
  unfold bridgeInside
  change l.x b∉(h.x f::(if h.s then
      [h.x (!f),p.q,p.z,p.w,G.apex,q.z,q.w,q.q]
      else [h.x (!f),p.q,p.w,p.z,G.apex,q.w,q.z,q.q])++[k.x g,k.x (!g)])
  cases e:h.s <;> simp [e,hb0,hb1,E0,E1,E2,E3,E4,E5,E6]

theorem cross_pair_closes {G:Geometry} {H:List Triple}
    (C:Contains G H) (F:FullCross G) (O:IncludesOwn G)
    {h k:HInfo} (hh:h∈G.hubs) (hk:k∈G.hubs) (S:h.s≠k.s) (f g:Bool)
    (M:canonical (k.x g) (k.x (!g)) (h.x f)∉H) :
    ∃ s, Semicycle (canonical (k.x g) (k.x (!g)) (h.x f)::H) (h.x f) s := by
  have V := cross_valid C F O hh hk S f g
  have N := cross_nodup hh hk S f g
  have DD : Distinct (k.x g) (k.x (!g)) (h.x f) := by
    have U := (hub_center C hk g).1.2.2
    refine ⟨U,?_,?_⟩ <;> intro E <;>
      exact S (congrArg HInfo.s (old_face_unique hh hk E.symm).1)
  exact ⟨_,valid_vertex_close (bridgeInside G h k f g) V N M DD⟩

theorem cross_leaf_closes {G:Geometry} {H:List Triple}
    (C:Contains G H) (F:FullCross G) (O:IncludesOwn G)
    {h k l:HInfo} (hh:h∈G.hubs) (hk:k∈G.hubs) (hl:l∈G.hubs)
    (S:h.s≠k.s) (same:k.s=l.s) (LT:k.id<l.id) (f g b:Bool)
    (M:canonical (k.x (!g)) (l.x b) (h.x f)∉H) :
    ∃ s, Semicycle (canonical (k.x (!g)) (l.x b) (h.x f)::H) (h.x f) s := by
  have V := cross_valid C F O hh hk S f g
  have N := cross_nodup hh hk S f g
  have E := hub_fan C hk hl same LT g b
  let P:=bridgeInside G h k f g
  have V' : validWindows H (h.x f::(P++[k.x g])++[k.x (!g),l.x b]) := by
    have R:=valid_append_close (h.x f::P) V E
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using R
  have N' : (h.x f::(P++[k.x g])++[k.x (!g),l.x b]).Nodup := by
    have M' := destination_other_old_missing hh hk hl S same LT f g b
    have B : ((h.x f::P++[k.x g,k.x (!g)])++[l.x b]).Nodup :=
      List.pairwise_append.mpr ⟨N,by simp,by intro u hu v hv; simp at hv; subst v; exact fun e=>M' (e ▸ hu)⟩
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using B
  have DD : Distinct (k.x (!g)) (l.x b) (h.x f) := by
    refine ⟨E.1.2.2,?_,?_⟩ <;> intro eq
    · exact S (congrArg HInfo.s (old_face_unique hh hk eq.symm).1)
    · exact S ((congrArg HInfo.s (old_face_unique hh hl eq.symm).1).trans same.symm)
  exact ⟨_,valid_vertex_close (P++[k.x g]) V' N' M DD⟩


theorem canonical_tail_swap (a b c:Nat) : canonical a b c=canonical a c b := by
  exact (canon_rev a b c).trans (canon_rotate c b a |>.trans (canon_rotate b a c))

theorem mixed_closes {G:Geometry} {H:List Triple}
    (C:Contains G H) (F:FullCross G) (O:IncludesOwn G)
    {h k l:HInfo} (hh:h∈G.hubs) (hk:k∈G.hubs) (hl:l∈G.hubs)
    (S:h.s≠k.s) (same:k.s=l.s) (f g b:Bool)
    (NE:k.x g≠l.x b) (M:canonical (k.x g) (l.x b) (h.x f)∉H) :
    ∃ x s, Semicycle (canonical (k.x g) (l.x b) (h.x f)::H) x s := by
  rcases Nat.lt_trichotomy k.id l.id with LT|EQ|LT
  · have M' : canonical (k.x (!(!g))) (l.x b) (h.x f)∉H := by simpa using M
    obtain ⟨s,hs⟩ := cross_leaf_closes C F O hh hk hl S same LT f (!g) b M'
    exact ⟨h.x f,s,by simpa using hs⟩
  · have E := G.id_unique k hk l hl EQ
    subst l
    have E' : b=(!g) := by
      cases b <;> cases g <;> simp_all
    subst b
    obtain ⟨s,hs⟩:=cross_pair_closes C F O hh hk S f g M
    exact ⟨_,s,hs⟩
  · rw [canon_swap] at M ⊢
    have M' : canonical (l.x (!(!b))) (k.x g) (h.x f)∉H := by simpa using M
    have S' : h.s≠l.s := by rw [←same]; exact S
    obtain ⟨s,hs⟩ := cross_leaf_closes C F O hh hl hk S' same.symm LT f (!b) g M'
    exact ⟨h.x f,s,by simpa using hs⟩

theorem earliest_closes {G:Geometry} {H:List Triple}
    (C:Contains G H) {h k l:HInfo} (hh:h∈G.hubs) (hk:k∈G.hubs) (hl:l∈G.hubs)
    (SK:h.s=k.s) (SL:h.s=l.s) (LK:h.id≤k.id) (LL:h.id≤l.id) (f g b:Bool)
    (D:Distinct (h.x f) (k.x g) (l.x b)) (M:canonical (h.x f) (k.x g) (l.x b)∉H) :
    ∃ x s, Semicycle (canonical (h.x f) (k.x g) (l.x b)::H) x s := by
  by_cases EK:h.id=k.id
  · have E := G.id_unique h hh k hk EK
    subst k
    have F : g=(!f) := by cases g <;> cases f <;> simp_all [Distinct]
    subst g
    by_cases EL:h.id=l.id
    · have E := G.id_unique h hh l hl EL
      subst l
      cases b <;> cases f <;> simp_all [Distinct]
    · have E := hub_fan C hh hl SL (by omega) f b
      exact False.elim (M E.2)
  · by_cases EL:h.id=l.id
    · have E := G.id_unique h hh l hl EL
      subst l
      have F : b=(!f) := by cases b <;> cases f <;> simp_all [Distinct]
      subst b
      have E := hub_fan C hh hk SK (by omega) f g
      rw [canonical_tail_swap] at M
      exact False.elim (M E.2)
    · have E0 := has_rev (hub_fan C hh hk SK (by omega) f g)
      have E1' : Has H (h.x (!f)) (h.x f) (l.x b) :=
        by simpa using hub_fan C hh hl SL (by omega) (!f) b
      have D0 : h.x (!f)≠k.x g := by
        intro E
        exact EK (congrArg HInfo.id (old_face_unique hh hk E).1)
      have D1 : h.x (!f)≠l.x b := by
        intro E
        exact EL (congrArg HInfo.id (old_face_unique hh hl E).1)
      have HI : validWindows H [k.x g,h.x (!f),h.x f,l.x b] := ⟨E0,E1',True.intro⟩
      have NI : [k.x g,h.x (!f),h.x f,l.x b].Nodup := by
        have n0:=D.1
        have n1:=D.2.1
        have n2:=D.2.2
        have n3:=E0.1.2.2
        simp [Ne.symm D0,Ne.symm n0,n2,n3,D1,n1]
      rw [canonical_tail_swap] at M ⊢
      exact ⟨k.x g,_,valid_vertex_close [h.x (!f)] HI NI M
        ⟨D.2.1,D.1,Ne.symm D.2.2⟩⟩

theorem old_triples_close {G:Geometry} {H:List Triple}
    (C:Contains G H) (F:FullCross G) (O:IncludesOwn G)
    {h k l:HInfo} (hh:h∈G.hubs) (hk:k∈G.hubs) (hl:l∈G.hubs) (f g b:Bool)
    (D:Distinct (h.x f) (k.x g) (l.x b)) (M:canonical (h.x f) (k.x g) (l.x b)∉H) :
    ∃ x s, Semicycle (canonical (h.x f) (k.x g) (l.x b)::H) x s := by
  by_cases S0:h.s=k.s
  · by_cases S1:h.s=l.s
    · rcases Nat.le_total h.id k.id with H0|H0
      · rcases Nat.le_total h.id l.id with H1|H1
        · exact earliest_closes C hh hk hl S0 S1 H0 H1 f g b D M
        · rw [←canon_rotate (l.x b) (h.x f) (k.x g)] at M ⊢
          exact earliest_closes C hl hh hk S1.symm (S1.symm.trans S0) H1
            (Nat.le_trans H1 H0) b f g ⟨Ne.symm D.2.1,Ne.symm D.2.2,D.1⟩ M
      · rcases Nat.le_total k.id l.id with H1|H1
        · rw [canon_swap] at M ⊢
          exact earliest_closes C hk hh hl S0.symm (S0.symm.trans S1) H0 H1 g f b
            ⟨Ne.symm D.1,D.2.2,D.2.1⟩ M
        · rw [←canon_rotate (l.x b) (h.x f) (k.x g)] at M ⊢
          exact earliest_closes C hl hh hk S1.symm (S1.symm.trans S0) (Nat.le_trans H1 H0)
            H1 b f g ⟨Ne.symm D.2.1,Ne.symm D.2.2,D.1⟩ M
    · exact mixed_closes C F O hl hh hk (Ne.symm S1) S0 b f g D.1 M
  · by_cases S1:h.s=l.s
    · rw [canonical_tail_swap,←canon_rotate (k.x g) (h.x f) (l.x b)] at M ⊢
      -- The same-side pair is h,l; k is the first vertex of its walk.
      rw [canon_rotate] at M ⊢
      exact mixed_closes C F O hk hh hl (Ne.symm S0) S1 g f b D.2.1 M
    · have S2:k.s=l.s := by cases ah:h.s <;> cases ak:k.s <;> cases al:l.s <;> simp_all
      rw [canon_rotate] at M ⊢
      exact mixed_closes C F O hh hk hl S0 S2 f g b D.2.2 M

end Hypertree.Portal

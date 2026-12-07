module

public import ReuseEncode

@[expose] public section

namespace Hypertree.Portal.Reuse

theorem tag_ranges (s:Bool) (f:Bool) :
    ot s f<4 ∧ (4≤qt s ∧ qt s<6) ∧ (7≤wt s ∧ wt s<9) ∧ 9≤zt s := by
  cases s <;> cases f <;> decide

theorem port_compare {G:Geometry} {p q:PInfo} (hp:p∈G.ports) (hq:q∈G.ports)
    {x:Nat} (hx:VertexOf x (p.z,p.w,p.q)) (hy:VertexOf x (q.z,q.w,q.q)) :
    (x=p.z ∧ x=q.z) ∨ (x=p.w ∧ x=q.w) ∨ (x=p.q ∧ x=q.q) := by
  have ⟨_,⟨_,_⟩,⟨_,_⟩,_⟩ := tag_ranges p.s false
  have ⟨_,⟨_,_⟩,⟨_,_⟩,_⟩ := tag_ranges q.s false
  obtain ⟨ha,hb,hc⟩:=G.port_tag p hp
  obtain ⟨hd,he,hf⟩:=G.port_tag q hq
  change x=p.z∨x=p.w∨x=p.q at hx
  change x=q.z∨x=q.w∨x=q.q at hy
  obtain hx|hx|hx:=hx <;> obtain hy|hy|hy:=hy
  all_goals
    first
    | exact Or.inl ⟨hx,hy⟩
    | exact Or.inr (Or.inl ⟨hx,hy⟩)
    | exact Or.inr (Or.inr ⟨hx,hy⟩)
    | (exfalso; have hm:=congrArg G.tag (hx.symm.trans hy); omega)

theorem port_share_without_colour {G:Geometry} {p r:PInfo} (hp:p∈G.ports) (hr:r∈G.ports)
    {a b:Nat} (hne:a≠b) (DistinctPorts:p≠r)
    (ha:VertexOf a (p.z,p.w,p.q)) (ha':VertexOf a (r.z,r.w,r.q))
    (hb:VertexOf b (p.z,p.w,p.q)) (hb':VertexOf b (r.z,r.w,r.q)) :
    (a≠p.q ∧ b≠p.q) ∧ a≠r.q ∧ b≠r.q := by
  obtain h1|h1|h1:=port_compare hp hr ha ha' <;> obtain h2|h2|h2:=port_compare hp hr hb hb'
  all_goals obtain ⟨hx,hx'⟩:=h1; obtain ⟨hy,hy'⟩:=h2
  all_goals try (exfalso; exact hne (hx.trans hy.symm))
  · have A:=template_distinct (Temp.port p hp)
    have B:=template_distinct (Temp.port r hr)
    exact ⟨⟨hx ▸ A.2.1,hy ▸ A.2.2⟩,hx' ▸ B.2.1,hy' ▸ B.2.2⟩
  · exact False.elim (DistinctPorts (G.matchZ p hp r hr (hx.symm.trans hx') (hy.symm.trans hy')))
  · have A:=template_distinct (Temp.port p hp)
    have B:=template_distinct (Temp.port r hr)
    exact ⟨⟨hx ▸ A.2.2,hy ▸ A.2.1⟩,hx' ▸ B.2.2,hy' ▸ B.2.1⟩
  · exact False.elim (DistinctPorts (G.matchW p hp r hr (hx.symm.trans hx') (hy.symm.trans hy')))
  · exact False.elim (DistinctPorts (G.matchZ p hp r hr (hy.symm.trans hy') (hx.symm.trans hx')))
  · exact False.elim (DistinctPorts (G.matchW p hp r hr (hy.symm.trans hy') (hx.symm.trans hx')))

theorem backbone_other_compare {G:Geometry} {z w z' w' x:Nat} {s t s' t':Bool}
    (hz:G.tag z=zt s) (hw:G.tag w=wt t) (hz':G.tag z'=zt s') (hw':G.tag w'=wt t')
    (hne:x≠G.apex) (h:VertexOf x (G.apex,z,w)) (h':VertexOf x (G.apex,z',w')) :
    (x=z ∧ x=z') ∨ (x=w ∧ x=w') := by
  change x=G.apex∨x=z∨x=w at h
  change x=G.apex∨x=z'∨x=w' at h'
  have ⟨_,_,_,hx⟩:=tag_ranges s false
  have ⟨_,_,⟨_,hy⟩,_⟩:=tag_ranges t false
  have ⟨_,_,_,hx'⟩:=tag_ranges s' false
  have ⟨_,_,⟨_,hy'⟩,_⟩:=tag_ranges t' false
  obtain hh|hh:=h.resolve_left hne <;> obtain hg|hg:=h'.resolve_left hne
  · exact Or.inl ⟨hh,hg⟩
  · exfalso; have htg:=congrArg G.tag (hh.symm.trans hg); omega
  · exfalso; have htg:=congrArg G.tag (hh.symm.trans hg); omega
  · exact Or.inr ⟨hh,hg⟩

theorem backbone_two_unique {G:Geometry} {z w z' w' a b:Nat} {s t s' t':Bool}
    (hz:G.tag z=zt s) (hw:G.tag w=wt t) (hz':G.tag z'=zt s') (hw':G.tag w'=wt t')
    (ha:VertexOf a (G.apex,z,w)) (ha':VertexOf a (G.apex,z',w'))
    (hb:VertexOf b (G.apex,z,w)) (hb':VertexOf b (G.apex,z',w'))
    (hne:a≠b) (h1:a≠G.apex) (h2:b≠G.apex) :
    (G.apex,z,w)=(G.apex,z',w') := by
  obtain ⟨hL,hR⟩|⟨hL,hR⟩:=backbone_other_compare hz hw hz' hw' h1 ha ha' <;>
    obtain ⟨hL',hR'⟩|⟨hL',hR'⟩:=backbone_other_compare hz hw hz' hw' h2 hb hb'
  · exact False.elim (hne (hL.trans hL'.symm))
  · simp [hL.symm.trans hR,hL'.symm.trans hR']
  · simp [hL.symm.trans hR,hL'.symm.trans hR']
  · exact False.elim (hne (hL.trans hL'.symm))

def ent (h:HInfo) (f:Bool) : Triple := (iface (h.p f),(h.p f).q,h.x f)

theorem entrance_compare {G:Geometry} {h k:HInfo} {f g:Bool} (hh:h∈G.hubs) (hk:k∈G.hubs)
    {x:Nat} (hx:VertexOf x (ent h f)) (hx':VertexOf x (ent k g)) :
    (x=iface (h.p f) ∧ x=iface (k.p g)) ∨
    (x=(h.p f).q ∧ x=(k.p g).q) ∨ (x=h.x f ∧ x=k.x g) := by
  have h1:=ifaceTag G h hh f
  have h2:=hqTag G h hh f
  have h3:=oldTag_of G h hh f
  have k1:=ifaceTag G k hk g
  have k2:=hqTag G k hk g
  have k3:=oldTag_of G k hk g
  have ha : 7≤G.tag (iface (h.p f)) := by
    rw [h1]
    cases h.s <;> decide
  have ka : 7≤G.tag (iface (k.p g)) := by
    rw [k1]
    cases k.s <;> decide
  have hb : 4≤G.tag (h.p f).q ∧ G.tag (h.p f).q<6 := by
    rw [h2]
    exact (tag_ranges h.s f).2.1
  have kb : 4≤G.tag (k.p g).q ∧ G.tag (k.p g).q<6 := by
    rw [k2]
    exact (tag_ranges k.s g).2.1
  have hc : G.tag (h.x f)<4 := h3 ▸ (tag_ranges h.s f).1
  have kc : G.tag (k.x g)<4 := k3 ▸ (tag_ranges k.s g).1
  change x=iface (h.p f)∨x=(h.p f).q∨x=h.x f at hx
  change x=iface (k.p g)∨x=(k.p g).q∨x=k.x g at hx'
  obtain hx|hx|hx:=hx <;> obtain hy|hy|hy:=hx'
  all_goals
    first
    | exact Or.inl ⟨hx,hy⟩
    | exact Or.inr (Or.inl ⟨hx,hy⟩)
    | exact Or.inr (Or.inr ⟨hx,hy⟩)
    | (exfalso; have hm:=congrArg G.tag (hx.symm.trans hy); omega)

theorem hub_old_unique {G:Geometry} {h k:HInfo} (hh:h∈G.hubs) (hk:k∈G.hubs)
    {f g:Bool} (he:h.x f=k.x g) : h=k ∧ f=g := by
  have hi:=congrArg G.owner he
  rw [G.hubOwner h hh f,G.hubOwner k hk g] at hi
  have hs := G.id_unique h hh k hk hi
  subst k
  have ht:=congrArg G.tag he
  rw [oldTag_of G h hh f,oldTag_of G h hh g] at ht
  have hfg : f=g := by
    cases f <;> cases g <;> simp [ot,bit] at ht ⊢ <;> omega
  exact ⟨rfl,hfg⟩

theorem entrance_port_unique {G:Geometry} {h k:HInfo} (hh:h∈G.hubs) (hk:k∈G.hubs)
    {f g:Bool} (he:iface (h.p f)=iface (k.p g)) (he':(h.p f).q=(k.p g).q) :
    h=k ∧ f=g := by
  have hp := G.hub_port h hh f
  have hq := G.hub_port k hk g
  have hst : (h.p f).s=(k.p g).s := by
    have ht:=congrArg G.tag he'
    rw [(G.port_tag _ hp.1).2.2,(G.port_tag _ hq.1).2.2] at ht
    cases hs:(h.p f).s <;> cases ht':(k.p g).s <;> simp [hs,ht',qt,bit] at ht ⊢
  have hh' : h.p f=k.p g := by
    unfold iface at he
    cases hs:(h.p f).s
    · have kt : (k.p g).s=false := hst.symm.trans hs
      simp only [hs,kt,ite_false,Bool.false_eq_true] at he
      exact G.matchW _ hp.1 _ hq.1 he he'
    · have kt : (k.p g).s=true := hst.symm.trans hs
      simp only [hs,kt,ite_true] at he
      exact G.matchZ _ hp.1 _ hq.1 he he'
  exact G.port_unique h hh k hk f g hh'

theorem entrance_two_unique {G:Geometry} {h k:HInfo} {f g:Bool}
    (hh:h∈G.hubs) (hk:k∈G.hubs) {a b:Nat} (hne:a≠b)
    (ha:VertexOf a (ent h f)) (ha':VertexOf a (ent k g))
    (hb:VertexOf b (ent h f)) (hb':VertexOf b (ent k g)) : ent h f=ent k g := by
  obtain h1|h1|h1:=entrance_compare hh hk ha ha' <;> obtain h2|h2|h2:=entrance_compare hh hk hb hb'
  all_goals obtain ⟨hx,hx'⟩:=h1; obtain ⟨hy,hy'⟩:=h2
  all_goals try (exfalso; omega)
  · obtain ⟨rfl,rfl⟩:=entrance_port_unique hh hk (hx.symm.trans hx') (hy.symm.trans hy')
    rfl
  · obtain ⟨rfl,rfl⟩:=hub_old_unique hh hk (hy.symm.trans hy')
    rfl
  · obtain ⟨rfl,rfl⟩:=entrance_port_unique hh hk (hy.symm.trans hy') (hx.symm.trans hx')
    rfl
  · obtain ⟨rfl,rfl⟩:=hub_old_unique hh hk (hy.symm.trans hy')
    rfl
  · obtain ⟨rfl,rfl⟩:=hub_old_unique hh hk (hx.symm.trans hx')
    rfl
  · obtain ⟨rfl,rfl⟩:=hub_old_unique hh hk (hx.symm.trans hx')
    rfl

def hubTri (h:HInfo) : Triple := (h.p0.q,h.a,h.b)

theorem hub_two_unique {G:Geometry} {h k:HInfo} (hh:h∈G.hubs) (hk:k∈G.hubs)
    {a b:Nat} (hne:a≠b)
    (ha:VertexOf a (hubTri h)) (ha':VertexOf a (hubTri k))
    (hb:VertexOf b (hubTri h)) (hb':VertexOf b (hubTri k)) :
    hubTri h=hubTri k := by
  have pick (x:Nat) (hx:VertexOf x (hubTri h)) (hx':VertexOf x (hubTri k)) :
      (x=h.p0.q ∧ x=k.p0.q) ∨ h=k := by
    have ha := oldTag_of G h hh false
    have ha' := oldTag_of G h hh true
    have hb := oldTag_of G k hk false
    have hb' := oldTag_of G k hk true
    have hq := hqTag G h hh false
    have kq := hqTag G k hk false
    have rh := tag_ranges h.s false
    have rh':=tag_ranges h.s true
    have rk := tag_ranges k.s false
    have rk':=tag_ranges k.s true
    change G.tag h.p0.q=qt h.s at hq
    change G.tag k.p0.q=qt k.s at kq
    change x=h.p0.q∨x=h.x false∨x=h.x true at hx
    change x=k.p0.q∨x=k.x false∨x=k.x true at hx'
    obtain hx|hx|hx:=hx <;> obtain hy|hy|hy:=hx'
    all_goals
      first
      | exact Or.inl ⟨hx,hy⟩
      | exact Or.inr (hub_old_unique hh hk (hx.symm.trans hy)).1
      | (exfalso; have hh' := congrArg G.tag (hx.symm.trans hy); omega)
  obtain ⟨ha,_⟩|ha:=pick _ ha ha'
  · obtain ⟨hb,_⟩|hb:=pick _ hb hb'
    · exact False.elim (hne (ha.trans hb.symm))
    · rw [hb]
  · rw [ha]

def fanTri (h k:HInfo) (f:Bool) : Triple := (h.a,h.b,k.x f)

theorem fan_old_tag {G:Geometry} {h k:HInfo} {f:Bool}
    (hh:h∈G.hubs) (hk:k∈G.hubs) {x:Nat} (hx:VertexOf x (fanTri h k f)) :
    G.tag x<4 := by
  change x=h.x false∨x=h.x true∨x=k.x f at hx
  obtain h'|h'|h':=hx
  · rw [h',oldTag_of G h hh false]; exact (tag_ranges h.s false).1
  · rw [h',oldTag_of G h hh true]; exact (tag_ranges h.s true).1
  · rw [h',oldTag_of G k hk f]; exact (tag_ranges k.s f).1

theorem fan_center_owner {G:Geometry} {h k:HInfo} {f:Bool}
    (hh:h∈G.hubs) {x:Nat} (hx:VertexOf x (fanTri h k f)) (hne:x≠k.x f) :
    G.owner x=h.id := by
  change x=h.x false∨x=h.x true∨x=k.x f at hx
  obtain h'|h'|h':=hx
  · rw [h',G.hubOwner h hh false]
  · rw [h',G.hubOwner h hh true]
  · exact False.elim (hne h')

theorem fan_pair_identify {G:Geometry} {h k:HInfo} {f:Bool} (hh:h∈G.hubs) (hk:k∈G.hubs)
    (hl:h.id<k.id) {a b:Nat} (ha:VertexOf a (fanTri h k f)) (hb:VertexOf b (fanTri h k f))
    (hab:G.owner a<G.owner b) :
    G.owner a=h.id ∧ b=k.x f := by
  have hone : a≠k.x f := by
    intro h
    have hoa := congrArg G.owner h
    rw [G.hubOwner k hk f] at hoa
    by_cases h':b=k.x f
    · have hob := congrArg G.owner h'
      rw [G.hubOwner k hk f] at hob
      omega
    · have hob:=fan_center_owner hh hb h'
      omega
  have hm := fan_center_owner hh ha hone
  have htwo : b=k.x f := by
    by_cases h:b=k.x f
    · exact h
    · have hob:=fan_center_owner hh hb h
      omega
  exact ⟨hm,htwo⟩

theorem fan_leaf_two_unique {G:Geometry} {h k j l:HInfo} {f g:Bool}
    (hh:h∈G.hubs) (hk:k∈G.hubs) (hj:j∈G.hubs) (hl:l∈G.hubs)
    (hi:h.id<k.id) (hi':j.id<l.id)
    {a b:Nat} (hne:a≠b)
    (ha:VertexOf a (fanTri h k f)) (hb:VertexOf b (fanTri h k f))
    (ha':VertexOf a (fanTri j l g)) (hb':VertexOf b (fanTri j l g))
    (leaf:a=k.x f∨b=k.x f) :
    fanTri h k f = fanTri j l g := by
  have doCase (x y:Nat) (hx:VertexOf x (fanTri h k f)) (hy:VertexOf y (fanTri h k f))
      (hx':VertexOf x (fanTri j l g)) (hy':VertexOf y (fanTri j l g))
      (hne:x≠y) (he:y=k.x f) : fanTri h k f=fanTri j l g := by
    have hxOwn := fan_center_owner hh hx (fun he'=>hne (he'.trans he.symm))
    have hyOwn := congrArg G.owner he
    rw [G.hubOwner k hk f] at hyOwn
    have horder : G.owner x < G.owner y := by omega
    obtain ⟨h1,h2⟩ := fan_pair_identify hj hl hi' hx' hy' horder
    have hc : h=j := G.id_unique h hh j hj (hxOwn.symm.trans h1)
    have hd : k.x f=l.x g := he.symm.trans h2
    subst j
    simp [fanTri,hd]
  obtain h|h:=leaf
  · exact doCase b a hb ha hb' ha' (Ne.symm hne) h
  · exact doCase a b ha hb ha' hb' hne h

theorem fan_leaf_not_hub {G:Geometry} {h k j:HInfo} {f:Bool}
    (hh:h∈G.hubs) (hk:k∈G.hubs) (hj:j∈G.hubs) (hi:h.id<k.id)
    {a b:Nat} (hne:a≠b)
    (ha:VertexOf a (fanTri h k f)) (hb:VertexOf b (fanTri h k f))
    (ha':VertexOf a (hubTri j)) (hb':VertexOf b (hubTri j))
    (leaf:a=k.x f∨b=k.x f) : False := by
  have hubOld (x:Nat) (hx:VertexOf x (hubTri j)) (hOld:G.tag x<4) :
      G.owner x=j.id := by
    change x=j.p0.q∨x=j.x false∨x=j.x true at hx
    obtain hh|hh|hh:=hx
    · have hq:=hqTag G j hj false
      change G.tag j.p0.q=qt j.s at hq
      simp only [hh,hq] at hOld
      have hz:4≤qt j.s := (tag_ranges j.s false).2.1.1
      omega
    · rw [hh,G.hubOwner j hj false]
    · rw [hh,G.hubOwner j hj true]
  have haOwn := hubOld a ha' (fan_old_tag hh hk ha)
  have hbOwn := hubOld b hb' (fan_old_tag hh hk hb)
  obtain he|he:=leaf
  · have ha2 := congrArg G.owner he
    rw [G.hubOwner k hk f] at ha2
    have hb2 := fan_center_owner hh hb (fun ht=>hne (he.trans ht.symm))
    omega
  · have hb2 := congrArg G.owner he
    rw [G.hubOwner k hk f] at hb2
    have ha2 := fan_center_owner hh ha (fun ht=>hne (ht.trans he.symm))
    omega

end Hypertree.Portal.Reuse

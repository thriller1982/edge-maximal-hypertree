import ComponentSize

namespace Hypertree
open GraphCount

def pairDomain (L : List Nat) : List (Nat×Nat) :=
  L.flatMap (fun a=>L.map (fun b=>(a,b)))

theorem mem_pairDomain (L : List Nat) (a b:Nat) :
    (a,b)∈pairDomain L ↔ a∈L ∧ b∈L := by
  simp [pairDomain,List.mem_flatMap,List.mem_map]

theorem nodup_pairDomain (L : List Nat) (hd:L.Nodup) : (pairDomain L).Nodup := by
  have nh (K:List Nat) (hn:K.Nodup) :
      (K.flatMap (fun a=>L.map (fun b=>(a,b)))).Nodup := by
    induction K with
    | nil => simp
    | cons a k ih =>
      obtain ⟨ha,hk⟩ := List.nodup_cons.mp hn
      simp only [List.flatMap_cons,List.Nodup,List.pairwise_append]
      refine ⟨?_,ih hk,?_⟩
      · have hr (K:List Nat) (nd:K.Nodup) : (K.map (fun b=>(a,b))).Nodup := by
          induction K with
          | nil => simp
          | cons b l ih =>
            obtain ⟨hh,hnd⟩ := List.nodup_cons.mp nd
            rw [List.map_cons,List.nodup_cons]
            constructor
            · intro hx
              obtain ⟨u,hu,he⟩ := List.mem_map.mp hx
              have he' : u=b := congrArg Prod.snd he
              exact hh (he' ▸ hu)
            · exact ih hnd
        exact hr L hd
      · intro x hx y hy heq
        subst y
        obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
        obtain ⟨v,hv,hmap⟩ := List.mem_flatMap.mp hy
        obtain ⟨w,_,he⟩ := List.mem_map.mp hmap
        have hv' : v=a := congrArg Prod.fst he
        exact ha (hv' ▸ hv)
  exact nh L hd

noncomputable def shadowBool (H : List Triple) (a b : Nat) : Bool :=
  @decide (Shadow H a b) (Classical.propDecidable _)

theorem shadowBool_iff (H : List Triple) (a b : Nat) :
    shadowBool H a b=true ↔ Shadow H a b := by
  classical
  unfold shadowBool
  exact decide_eq_true_iff

theorem shadowBool_symm (H : List Triple) (a b : Nat) : shadowBool H a b=shadowBool H b a := by
  cases h1:shadowBool H a b <;> cases h2:shadowBool H b a <;> try rfl
  · have h := (shadowBool_iff H a b).2 (shadow_symm ((shadowBool_iff H b a).1 h2))
    rw [h1] at h
    cases h
  · have h := (shadowBool_iff H b a).2 (shadow_symm ((shadowBool_iff H a b).1 h1))
    rw [h2] at h
    cases h

noncomputable def fullCompl (H : List Triple) (a b : Nat) : Bool :=
  !(a==b || shadowBool H a b)

theorem fullCompl_iff (H : List Triple) (a b : Nat) :
    fullCompl H a b=true ↔ a≠b ∧ ¬Shadow H a b := by
  unfold fullCompl
  simp [Bool.not_eq_true',Bool.or_eq_false_iff,Bool.eq_false_iff,shadowBool_iff]

theorem fullCompl_symm (H : List Triple) (a b : Nat) : fullCompl H a b=fullCompl H b a := by
  unfold fullCompl
  rw [shadowBool_symm H a b,BEq.comm]

noncomputable def pairSupport (L : List Nat) (H : List Triple) : List (Nat×Nat) :=
  (pairDomain L).filter (fun p=>shadowBool H p.1 p.2)

theorem mem_pairSupport {L : List Nat} {H : List Triple} {a b:Nat} :
    (a,b)∈pairSupport L H ↔ a∈L ∧ b∈L ∧ Shadow H a b := by
  simp [pairSupport,List.mem_filter,mem_pairDomain,shadowBool_iff,and_assoc]

theorem pairSupport_bound {H : List Triple} {z : Triple} (L : List Nat) (ld:L.Nodup)
    (nd:H.Nodup) (hz:z∈H) :
    (pairSupport L (comp H z)).length ≤ 4*(comp H z).length+2 := by
  obtain ⟨vs,ks,cv⟩ := component_covers nd hz
  have hsub (p:Nat×Nat) (hp:p∈pairSupport L (comp H z)) : p∈ks := by
    obtain ⟨a,b⟩ := p
    obtain ⟨_,_,c,hc⟩ := mem_pairSupport.mp hp
    exact cv.2.2.2 _ hc.2 a b ⟨hc.1.1,vertex_of_canon_left rfl,vertex_of_canon_mid rfl⟩
  exact Nat.le_trans (length_le_mem _ ks ((nodup_pairDomain L ld).filter _) hsub) cv.2.1

theorem has_sub {H K : List Triple} {a b c : Nat}
    (hs:Has H a b c) (sub:∀ e∈H,e∈K) : Has K a b c :=
  ⟨hs.1,sub _ hs.2⟩

theorem shared_reach {H : List Triple} {a b c d : Nat}
    (hc:Has H a b c) (hd:Has H a b d) : TightReach H (canonical a b c) (canonical a b d) := by
  have r : TightReach H (canonical c a b) (canonical a b d) :=
    .step (.refl _ (has_rotate (has_rotate hc)).2) (has_rotate (has_rotate hc)) hd
  rw [←(canon_rotate a b c).trans (canon_rotate b c a)] at r
  exact r

theorem codeg_vertex_and_three {H : List Triple} {n a b x : Nat} {z : Triple}
    (hMax:SemicycleSaturated n H) (ha:a<n) (hb:b<n) (hx:x<n) (hab:a≠b)
    (hs:Shadow (comp H z) a b) (hax:fullCompl H a x=true) (hbx:fullCompl H b x=true) :
    (∃ e∈comp H z, VertexOf x e) ∧ 3≤(comp H z).length := by
  obtain ⟨ne1,no1⟩ := (fullCompl_iff H x a).1 (fullCompl_symm H a x ▸ hax)
  obtain ⟨ne2,no2⟩ := (fullCompl_iff H x b).1 (fullCompl_symm H b x ▸ hbx)
  obtain ⟨i,j,c,p,q,d,f,hij,hc,hl,hr,hd,hf,hn⟩ :=
    wedge_of_edge_maximal_witness hMax ⟨ne1,ne2,hab⟩ hx ha hb no1 no2
  obtain ⟨k,hk⟩ := hs
  have hre : TightReach H z (canonical a b k) := mem_comp.mp hk.2
  have hkH : Has H a b k := ⟨hk.1,reach_end hre⟩
  have hj : TightReach H (canonical a b k) (canonical i j c) := by
    obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ := hij
    · exact shared_reach hkH hc
    · rw [canon_swap _ _ c]
      exact shared_reach hkH (has_swap hc)
  have hit := reach_trans hre hj
  have hid := TightReach.step hit hc hd
  have hif := TightReach.step hid hd hf
  have hl' := reach_trans hit hr
  refine ⟨⟨canonical p q x,mem_comp.mpr hl',vertex_of_canon_right rfl⟩,?_⟩
  have hsub : ∀ e∈[canonical i j c,canonical j c d,canonical c d f], e∈comp H z := by
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    obtain rfl | rfl | rfl := he
    · exact mem_comp.mpr hit
    · exact mem_comp.mpr hid
    · exact mem_comp.mpr hif
  exact length_le_mem _ _ hn hsub

theorem codeg_of_component_bound {H : List Triple} {n a b : Nat} {z : Triple}
    (hMax:SemicycleSaturated n H) (ha:a<n) (hb:b<n) (hab:a≠b)
    (hs:Shadow (comp H z) a b) :
    codeg (List.range n) (fullCompl H) a b ≤ (comp H z).length+2 ∧
     (0 < codeg (List.range n) (fullCompl H) a b → 3 ≤ (comp H z).length) := by
  have hzh : z∈H := by
    obtain ⟨c,hc⟩ := hs
    exact reach_start (mem_comp.mp hc.2)
  obtain ⟨vs,ks,cv⟩ := component_covers hMax.1.1 hzh
  let L := (List.range n).filter (fun x=>fullCompl H a x && fullCompl H b x)
  have hpoint : ∀ x∈L, (∃ e∈comp H z, VertexOf x e) ∧ 3≤(comp H z).length := by
    intro x hx
    obtain ⟨hh,hv⟩ := List.mem_filter.mp hx
    have ⟨hax,hbx⟩ := Bool.and_eq_true_iff.mp hv
    exact codeg_vertex_and_three hMax ha hb (List.mem_range.mp hh) hab hs hax hbx
  constructor
  · have hsub : ∀ x∈L, x∈vs := by
      intro x hx
      obtain ⟨e,he,he'⟩ := (hpoint x hx).1
      exact cv.2.2.1 _ he _ he'
    exact Nat.le_trans (length_le_mem L vs ((List.nodup_range n).filter _) hsub) cv.1
  · intro hp
    have neq : L≠[] := by
      intro h
      change 0<L.length at hp
      simp [h] at hp
    exact (hpoint _ (List.head_mem neq)).2

theorem codeg_of_component_sharp {H : List Triple} {n a b : Nat} {z : Triple}
    (hMax:SemicycleSaturated n H) (ha:a<n) (hb:b<n) (hab:a≠b)
    (hs:Shadow (comp H z) a b) :
    codeg (List.range n) (fullCompl H) a b ≤ (comp H z).length-1 := by
  obtain ⟨c,hc⟩ := hs
  have hr := mem_comp.mp hc.2
  have C : Has H a b c := ⟨hc.1,reach_end hr⟩
  obtain ⟨vs,ks,cv⟩ := component_covers hMax.1.1 (reach_start hr)
  let L := (List.range n).filter (fun x=>fullCompl H a x && fullCompl H b x)
  have point : ∀ x∈L, x∉[a,b,c] ∧ x∈vs := by
    intro x hx
    obtain ⟨hl,hk⟩ := List.mem_filter.mp hx
    have ⟨hax,hbx⟩ := Bool.and_eq_true_iff.mp hk
    have ⟨ha',han⟩ := (fullCompl_iff H a x).1 hax
    have ⟨hb',_⟩ := (fullCompl_iff H b x).1 hbx
    have hcn : x≠c := by
      intro hh
      subst x
      exact han ⟨b,has_swap (has_rotate (has_rotate C))⟩
    have hLoc := (codeg_vertex_and_three hMax ha hb (List.mem_range.mp hl) hab ⟨c,hc⟩ hax hbx).1
    obtain ⟨e,hm,he⟩ := hLoc
    exact ⟨by simp [Ne.symm ha',Ne.symm hb',hcn],cv.2.2.1 _ hm _ he⟩
  have hv : ∀ x∈[a,b,c]++L, x∈vs := by
    intro x hx
    obtain hx | hx := List.mem_append.mp hx
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      obtain rfl | rfl | rfl := hx
      · exact cv.2.2.1 _ hc.2 _ (vertex_of_canon_left rfl)
      · exact cv.2.2.1 _ hc.2 _ (vertex_of_canon_mid rfl)
      · exact cv.2.2.1 _ hc.2 _ (vertex_of_canon_right rfl)
    · exact (point x hx).2
  have hn : ([a,b,c]++L).Nodup := by
    simp only [List.Nodup,List.pairwise_append]
    refine ⟨?_,(List.nodup_range n).filter _,?_⟩
    · have ⟨h1,h2,h3⟩ := C.1
      simp [List.nodup_cons,h1,h2,h3]
    · intro x hx y hy he
      exact (point y hy).1 (he ▸ hx)
  have hbound:=Nat.le_trans (length_le_mem _ _ hn hv) cv.1
  change L.length≤(comp H z).length-1
  simp only [List.length_append,List.length_cons,List.length_nil] at hbound
  omega

theorem codeg_of_component_four_excluded {H : List Triple} {n a b : Nat} {z : Triple}
    (hMax:SemicycleSaturated n H) (ha:a<n) (hb:b<n) (hab:a≠b)
    (hs:Shadow (comp H z) a b) :
    codeg (List.range n) (fullCompl H) a b ≤ (comp H z).length-2 := by
  let L := (List.range n).filter (fun x=>fullCompl H a x && fullCompl H b x)
  change L.length≤(comp H z).length-2
  by_cases he : L=[]
  · simp [he]
  let x:=L.head he
  have hx : x∈L := List.head_mem he
  obtain ⟨hx1,hg⟩ := List.mem_filter.mp hx
  obtain ⟨hax,hbx⟩ := Bool.and_eq_true_iff.mp hg
  obtain ⟨hne1,hno1⟩ := (fullCompl_iff H x a).1 (fullCompl_symm H a x ▸ hax)
  obtain ⟨hne2,hno2⟩ := (fullCompl_iff H x b).1 (fullCompl_symm H b x ▸ hbx)
  obtain ⟨i,j,c,p,q,d,f,hij,hc,hl,hr,hd,hf,hn⟩ :=
    wedge_of_edge_maximal_witness hMax ⟨hne1,hne2,hab⟩ (List.mem_range.mp hx1) ha hb hno1 hno2
  obtain ⟨k,hk⟩ := hs
  have rz := mem_comp.mp hk.2
  have hstart : TightReach H z (canonical i j c) := by
    obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ := hij
    · exact reach_trans rz (shared_reach ⟨hk.1,reach_end rz⟩ hc)
    · rw [canon_swap _ _ c]
      exact reach_trans rz (shared_reach ⟨hk.1,reach_end rz⟩ (has_swap hc))
  have hnext := TightReach.step hstart hc hd
  have hi_d : i≠d := by
    intro he
    have hneq := (List.nodup_cons.mp hn).1
    apply hneq
    rw [←he,←canon_rotate i j c]
    simp
  obtain ⟨vs,ks,cv⟩ := component_covers hMax.1.1 (reach_start rz)
  have hsh (u:Nat) (hu:u∈L) : u∈vs := by
    obtain ⟨hbnd,hpair⟩ := (List.mem_filter.mp hu)
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp hpair
    obtain ⟨e,hm,hv⟩ := (codeg_vertex_and_three hMax ha hb (List.mem_range.mp hbnd) hab ⟨k,hk⟩ h1 h2).1
    exact cv.2.2.1 _ hm _ hv
  have havoid (u:Nat) (hu:u∈L) : u∉[i,j,c,d] := by
    obtain ⟨_,hpair⟩ := List.mem_filter.mp hu
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp hpair
    have hp : fullCompl H i u=true ∧ fullCompl H j u=true := by
      obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ := hij
      · exact ⟨h1,h2⟩
      · exact ⟨h2,h1⟩
    obtain ⟨hi,hic⟩ := (fullCompl_iff H i u).1 hp.1
    obtain ⟨hj,hjd⟩ := (fullCompl_iff H j u).1 hp.2
    have huv : u≠c := by intro hh; rw [hh] at hic; exact hic ⟨j,has_swap (has_rotate (has_rotate hc))⟩
    have hud : u≠d := by intro hh; rw [hh] at hjd; exact hjd ⟨c,has_swap (has_rotate (has_rotate hd))⟩
    simp [Ne.symm hi,Ne.symm hj,huv,hud]
  have sub : ∀ u∈[i,j,c,d]++L,u∈vs := by
    intro u hu
    obtain hu | hu := List.mem_append.mp hu
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
      obtain rfl | rfl | rfl | rfl := hu
      · exact cv.2.2.1 _ (mem_comp.mpr hstart) _ (vertex_of_canon_left rfl)
      · exact cv.2.2.1 _ (mem_comp.mpr hstart) _ (vertex_of_canon_mid rfl)
      · exact cv.2.2.1 _ (mem_comp.mpr hstart) _ (vertex_of_canon_right rfl)
      · exact cv.2.2.1 _ (mem_comp.mpr hnext) _ (vertex_of_canon_right rfl)
    · exact hsh u hu
  have nd : ([i,j,c,d]++L).Nodup := by
    simp only [List.Nodup,List.pairwise_append]
    refine ⟨?_,(List.nodup_range n).filter _,?_⟩
    · obtain ⟨h1,h2,h3⟩:=hc.1
      obtain ⟨h4,h5,h6⟩:=hd.1
      simp [List.nodup_cons,h1,h2,h3,h5,h6,hi_d]
    · intro u hu v hv he
      exact (havoid v hv) (he ▸ hu)
  have hbound := Nat.le_trans (length_le_mem _ _ nd sub) cv.1
  simp only [List.length_append,List.length_cons,List.length_nil] at hbound
  omega

end Hypertree

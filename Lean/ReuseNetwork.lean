module

public import ReuseGuard
public import ReuseDanger

@[expose] public section

namespace Hypertree.Portal.Reuse

def armKind (s f:Bool) := 6+2*bit s+bit f
def hubKind (s:Bool) := 10+bit s
def plugKind (s:Bool) := 4+bit s
def coreKind (s:Bool) := 3*bit s

theorem coord_eq {e f:Triple} (h:e=f) : e.1=f.1 ∧ e.2.1=f.2.1 ∧ e.2.2=f.2.2 := by
  subst f
  exact ⟨rfl,rfl,rfl⟩

theorem arm_return_impossible {G:Geometry} {r a q b r':Nat} (s f:Bool)
    (L:Encoding G r a q (kindPerm .p021 (armKind s f)))
    (C:Encoding G a q b (kindPerm (if f then .p201 else .p102) (hubKind s)))
    (R:Encoding G q b r' (kindPerm .p120 (armKind s (!f)))) : r≠r' := by
  obtain ⟨l,eL,pL⟩:=encoding_fixed L
  obtain ⟨u,hu,hsu,ee⟩:=inv_fixed_arm eL
  obtain ⟨c,eC,pC⟩:=encoding_fixed C
  have hcf := by
    change kindFamily (10+bit s)=3
    exact fam_hub s
  obtain ⟨h,hh,ec⟩:=inv_hub eC hcf
  obtain ⟨r0,eR,pR⟩:=encoding_fixed R
  obtain ⟨w,hw,hsw,er⟩:=inv_fixed_arm eR
  rw [ee] at pL
  rw [ec] at pC
  rw [er] at pR
  have hm1 : G.owner a=u.id := by
    have hax : u.x f=a := (coord_eq pL).2.1
    rw [←hax,G.hubOwner u hu f]
  have hm2 : G.owner b=w.id := by
    have hbx : w.x (!f)=b := (coord_eq pR).2.1
    rw [←hbx,G.hubOwner w hw (!f)]
  have hc1 : G.owner a=h.id := by
    have he : h.x f=a := by cases f <;> exact (coord_eq pC).1
    rw [←he,G.hubOwner h hh f]
  have hc2 : G.owner b=h.id := by
    have he : h.x (!f)=b := by cases f <;> exact (coord_eq pC).2.2
    rw [←he,G.hubOwner h hh (!f)]
  have eq1 : u=h := G.id_unique u hu h hh (hm1.symm.trans hc1)
  have eq2 : w=h := G.id_unique w hw h hh (hm2.symm.trans hc2)
  subst u
  subst w
  have hs0 := (G.hub_port h hh false).2.1
  have hs1 := (G.hub_port h hh true).2.1
  have hwne := G.both_w h hh
  have hzne := G.both_z h hh
  have hr1 : iface (h.p f)=r := (coord_eq pL).1
  have hr2 : iface (h.p (!f))=r' := (coord_eq pR).2.2
  have hp0 : h.p0.s=s := hs0.trans hsu
  have hp1 : h.p1.s=s := hs1.trans hsu
  intro he
  have aux := hr1.trans (he.trans hr2.symm)
  cases f <;> cases s <;> simp [iface,HInfo.p,hp0,hp1] at aux
  · exact hwne aux
  · exact hzne aux
  · exact hwne aux.symm
  · exact hzne aux.symm

theorem backbone_return_impossible {G:Geometry} {a b c d e f g:Nat} (s r:Bool)
    (L:Encoding G a b c (kindPerm (if r then .p210 else .p201) (plugKind s)))
    (C:Encoding G c d e (kindPerm (if r then .p102 else .p201) (coreKind s)))
    (R:Encoding G e f g (kindPerm (if r then .p102 else .p012) (plugKind s)))
    (nd:(windows [a,b,c,d,e,f,g]).Nodup) : a≠g := by
  obtain ⟨l,el,pl⟩:=encoding_fixed L
  obtain ⟨u,hu,hsu,ee⟩:=inv_fixed_plug el
  obtain ⟨m,em,pm⟩:=encoding_fixed C
  have hcf : kindFamily (coreKind s)=0 := by cases s <;> decide
  obtain ⟨z,w,_,_,he,hcell,_,_⟩:=inv_back em hcf
  obtain ⟨rr,er,pr⟩:=encoding_fixed R
  obtain ⟨v,hv,hsv,ef⟩:=inv_fixed_plug er
  rw [ee] at pl
  rw [he] at pm
  rw [ef] at pr
  have hq1:u.q=a := by cases r <;> exact (coord_eq pl).1
  have hq2:v.q=g := by cases r <;> exact (coord_eq pr).2.2
  intro heq
  have hq : u.q=v.q := hq1.trans (heq.trans hq2.symm)
  have hequiv : u=v := by
    classical
    by_cases hu':u=v
    · exact hu'
    · cases r
      · have hce : w=u.w := (coord_eq pm).1.trans (coord_eq pl).2.2.symm
        have hde : z=v.z := (coord_eq pm).2.2.trans (coord_eq pr).1.symm
        rw [hce,hde] at hcell
        exact False.elim (G.induced v hv u hu (hsv.trans hsu.symm) hq.symm (Ne.symm hu') hcell)
      · have hce : z=u.z := (coord_eq pm).1.trans (coord_eq pl).2.2.symm
        have hde : w=v.w := (coord_eq pm).2.2.trans (coord_eq pr).1.symm
        rw [hce,hde] at hcell
        exact False.elim (G.induced u hu v hv (hsu.trans hsv.symm) hq hu' hcell)
  subst v
  have hbe:b=e := by
    cases r
    · exact (coord_eq pl).2.1.symm.trans (coord_eq pr).1
    · exact (coord_eq pl).2.1.symm.trans (coord_eq pr).1
  have hcand := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1
  apply hcand
  exact List.mem_cons.mpr (Or.inl (hbe ▸ canon_rotate b c d))

def Realizes (G:Geometry) (H:List Triple) : Prop :=
  ∀ e∈H,∃ k t, Temp G k t ∧ e=tripleCanon t

noncomputable def chosenCode (G:Geometry) (a b c:Nat) : Nat := by
  classical
  exact if h : ∃ i, Encoding G a b c i then Classical.choose h else 0

theorem chosenCode_valid {G:Geometry} {H:List Triple} (R:Realizes G H)
    {a b c:Nat} (h:Has H a b c) : Encoding G a b c (chosenCode G a b c) := by
  classical
  have hx : ∃ i, Encoding G a b c i := encoding_exists h.1 (R _ h.2)
  unfold chosenCode
  rw [dite_eq_left hx]
  exact Classical.choose_spec hx

theorem aligned_construction {G:Geometry} {H:List Triple} (R:Realizes G H) :
    Aligned H (chosenCode G) G.tag := by
  constructor
  · intro a b c hh
    have ⟨hl,ht⟩ := encoding_ids (chosenCode_valid R hh)
    exact ⟨hl,(coord_eq ht).1,(coord_eq ht).2.2⟩
  · intro a b c d h1 h2 hne
    exact encoding_step (chosenCode_valid R h1) (chosenCode_valid R h2) h1.1.2.2 hne

theorem network_cycleFree {G:Geometry} {H:List Triple} (R:Realizes G H) :
    CycleFree H := by
  intro a s hh
  let full:=a::(s++[a])
  let code:=chosenCode G
  let w:=stateWindows code full
  have htr : Trail H full := hh
  let C:=aligned_construction R
  have hc := code_valid C htr.2.1 htr.2.2
  have hf := first_role C htr
  have hl := last_role C htr
  have h1 : firstTags[w.head? |>.getD 0]! = G.tag a := hf
  have h2 : lastTags[w.getLast? |>.getD 0]! = G.tag a := by
    have hx : full.getLast?=some a := by
      unfold full
      rw [←List.cons_append,List.getLast?_concat]
    simpa [w,hx] using hl
  have hlen : 3≤w.length := (state_windows_length code full).symm ▸ three_windows_if_cycle hh
  have hd := route_precise hc (h1.trans h2.symm) hlen
  have len_eq : w.length=s.length := by
    unfold w
    rw [state_windows_length,length_windows]
    simp [full]
  obtain H1|H2:=hd
  · have hx : s.length=3 := by
      rw [←len_eq]
      change w.length=3
      change w∈badArms at H1
      simp only [badArms,List.mem_cons,List.not_mem_nil,or_false] at H1
      obtain h|h|h|h:=H1 <;> rw [h] <;> rfl
    obtain ⟨b,c,d,heq⟩ := list_len_closed5 (x:=a) hx
    have ht : Trail H [a,b,c,d,a] := heq ▸ htr
    change stateWindows code (a::(s++[a]))∈badArms at H1
    rw [heq] at H1
    change [code a b c,code b c d,code c d a]∈badArms at H1
    have A:=chosenCode_valid R ht.2.1.1
    have B:=chosenCode_valid R ht.2.1.2.1
    have C:=chosenCode_valid R ht.2.1.2.2.1
    simp only [badArms,List.mem_cons,List.not_mem_nil,or_false,List.cons.injEq] at H1
    obtain ⟨hu,hv,hw,_⟩|⟨hu,hv,hw,_⟩|⟨hu,hv,hw,_⟩|⟨hu,hv,hw,_⟩:=H1 <;>
      change code a b c = _ at hu <;> change code b c d = _ at hv <;> change code c d a = _ at hw <;>
      change Encoding G a b c (code a b c) at A <;>
      change Encoding G b c d (code b c d) at B <;>
      change Encoding G c d a (code c d a) at C <;> rw [hu] at A <;> rw [hv] at B <;> rw [hw] at C
    · exact (arm_return_impossible false false A B C) rfl
    · exact (arm_return_impossible false true A B C) rfl
    · exact (arm_return_impossible true false A B C) rfl
    · exact (arm_return_impossible true true A B C) rfl
  · have hx : s.length=5 := by
      rw [←len_eq]
      change w.length=5
      change w∈badBackbone at H2
      simp only [badBackbone,List.mem_cons,List.not_mem_nil,or_false] at H2
      obtain h|h|h|h:=H2 <;> rw [h] <;> rfl
    obtain ⟨b,c,d,e,f,heq⟩ := list_len_closed7 (x:=a) hx
    have ht : Trail H [a,b,c,d,e,f,a] := heq ▸ htr
    change stateWindows code (a::(s++[a]))∈badBackbone at H2
    rw [heq] at H2
    change [code a b c,code b c d,code c d e,code d e f,code e f a]∈badBackbone at H2
    have A:=chosenCode_valid R ht.2.1.1
    have B:=chosenCode_valid R ht.2.1.2.2.1
    have C:=chosenCode_valid R ht.2.1.2.2.2.2.1
    simp only [badBackbone,List.mem_cons,List.not_mem_nil,or_false,List.cons.injEq] at H2
    obtain ⟨hu,_,hv,_,hw,_⟩|⟨hu,_,hv,_,hw,_⟩|⟨hu,_,hv,_,hw,_⟩|⟨hu,_,hv,_,hw,_⟩:=H2 <;>
      change code a b c = _ at hu <;> change code c d e = _ at hv <;> change code e f a = _ at hw <;>
      change Encoding G a b c (code a b c) at A <;>
      change Encoding G c d e (code c d e) at B <;>
      change Encoding G e f a (code e f a) at C <;> rw [hu] at A <;> rw [hv] at B <;> rw [hw] at C
    · exact (backbone_return_impossible false false A B C ht.2.2) rfl
    · exact (backbone_return_impossible false true A B C ht.2.2) rfl
    · exact (backbone_return_impossible true false A B C ht.2.2) rfl
    · exact (backbone_return_impossible true true A B C ht.2.2) rfl

end Hypertree.Portal.Reuse

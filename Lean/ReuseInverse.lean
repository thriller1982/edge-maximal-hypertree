module

public import ReuseEncode
public import ReuseCollision

@[expose] public section

namespace Hypertree.Portal.Reuse

theorem fam_back (s t:Bool) : kindFamily (2*bit s+bit t)=0 := by cases s <;> cases t <;> decide
theorem fam_plug (s:Bool) : kindFamily (4+bit s)=1 := by cases s <;> decide
theorem fam_arm (s f:Bool) : kindFamily (6+2*bit s+bit f)=2 := by cases s <;> cases f <;> decide
theorem fam_hub (s:Bool) : kindFamily (10+bit s)=3 := by cases s <;> decide
theorem fam_fan (s f:Bool) : kindFamily (12+2*bit s+bit f)=4 := by cases s <;> cases f <;> decide

theorem inv_back {G:Geometry} {k:Nat} {e:Triple} (ht:Temp G k e) (hf:kindFamily k=0) :
    ∃ z w s t, e=(G.apex,z,w) ∧ G.cell z w ∧ G.tag z=zt s ∧ G.tag w=wt t := by
  cases ht with
  | backbone s t h hz hw => exact ⟨_,_,s,t,rfl,h,hz,hw⟩
  | port p h => simp [fam_plug] at hf
  | entrance h f hh => simp [fam_arm] at hf
  | center h hh => simp [fam_hub] at hf
  | leaf h k f hh hk hs hl => simp [fam_fan] at hf

theorem inv_plug {G:Geometry} {k:Nat} {e:Triple} (ht:Temp G k e) (hf:kindFamily k=1) :
    ∃ p∈G.ports,e=(p.z,p.w,p.q) := by
  cases ht with
  | backbone s t h hz hw => simp [fam_back] at hf
  | port p h => exact ⟨p,h,rfl⟩
  | entrance h f hh => simp [fam_arm] at hf
  | center h hh => simp [fam_hub] at hf
  | leaf h k f hh hk hs hl => simp [fam_fan] at hf

theorem inv_arm {G:Geometry} {k:Nat} {e:Triple} (ht:Temp G k e) (hf:kindFamily k=2) :
    ∃ h∈G.hubs,∃ f,e=ent h f := by
  cases ht with
  | backbone s t h hz hw => simp [fam_back] at hf
  | port p h => simp [fam_plug] at hf
  | entrance h f hh => exact ⟨h,hh,f,rfl⟩
  | center h hh => simp [fam_hub] at hf
  | leaf h k f hh hk hs hl => simp [fam_fan] at hf

theorem inv_hub {G:Geometry} {k:Nat} {e:Triple} (ht:Temp G k e) (hf:kindFamily k=3) :
    ∃ h∈G.hubs,e=hubTri h := by
  cases ht with
  | backbone s t h hz hw => simp [fam_back] at hf
  | port p h => simp [fam_plug] at hf
  | entrance h f hh => simp [fam_arm] at hf
  | center h hh => exact ⟨h,hh,rfl⟩
  | leaf h k f hh hk hs hl => simp [fam_fan] at hf

theorem inv_fan {G:Geometry} {k:Nat} {e:Triple} (ht:Temp G k e) (hf:kindFamily k=4) :
    ∃ a∈G.hubs,∃ b∈G.hubs,∃ f,a.s=b.s ∧ a.id<b.id ∧ e=fanTri a b f := by
  cases ht with
  | backbone s t h hz hw => simp [fam_back] at hf
  | port p h => simp [fam_plug] at hf
  | entrance h f hh => simp [fam_arm] at hf
  | center h hh => simp [fam_hub] at hf
  | leaf h k f hh hk hs hl => exact ⟨h,hh,k,hk,f,hs,hl,rfl⟩

theorem inv_fixed_plug {G:Geometry} {s:Bool} {e:Triple} (h:Temp G (4+bit s) e) :
    ∃ p∈G.ports, p.s=s ∧ e=(p.z,p.w,p.q) := by
  obtain ⟨p,hp,he⟩:=inv_plug h (fam_plug s)
  have htmp:=template_tags h
  have tagq := (G.port_tag p hp).2.2
  have ha : (tagTriple G.tag e).2.2=qt s := by
    rw [htmp.2]
    cases s <;> decide
  rw [he] at ha
  change G.tag p.q=qt s at ha
  rw [tagq] at ha
  have hs:p.s=s := by cases h':p.s <;> cases s <;> simp [h',qt,bit] at ha ⊢
  exact ⟨p,hp,hs,he⟩

theorem inv_fixed_arm {G:Geometry} {s f:Bool} {e:Triple} (h:Temp G (6+2*bit s+bit f) e) :
    ∃ h'∈G.hubs,h'.s=s ∧ e=ent h' f := by
  obtain ⟨h',hh,face,he⟩:=inv_arm h (fam_arm s f)
  have ht := template_tags h
  have h3 : (tagTriple G.tag e).2.2=ot s f := by
    rw [ht.2]
    cases s <;> cases f <;> decide
  rw [he] at h3
  change G.tag (h'.x face)=ot s f at h3
  rw [oldTag_of G h' hh face] at h3
  have hpair : h'.s=s ∧ face=f := by
    cases h1:h'.s <;> cases h2:face <;> cases s <;> cases f <;>
      simp [h1,h2,ot,bit] at h3 ⊢
  exact ⟨h',hh,hpair.1,hpair.2 ▸ he⟩

end Hypertree.Portal.Reuse

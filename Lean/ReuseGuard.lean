module

public import ReuseInverse
public import ReuseShapeTable

@[expose] public section

namespace Hypertree.Portal.Reuse

theorem last_noncenter_leaf {k:Nat} {p:Perm} {e:Triple} {a b c:Nat}
    (hk:k<16) (he:permute p e=(a,b,c)) (hf:centerLast (kindPerm p k)=false) :
    b=e.2.2 ∨ c=e.2.2 := by
  have hslot := (checked_index p hk).2.1
  have hs1 := congrArg (fun x:Triple=>x.2.1) hslot
  have hs2 := congrArg (fun x:Triple=>x.2.2) hslot
  change slots1[kindPerm p k]! = (slotTriple p).2.1 at hs1
  change slots2[kindPerm p k]! = (slotTriple p).2.2 at hs2
  simp only [centerLast,hs1,hs2] at hf
  rcases e with ⟨x,y,z⟩
  cases p <;> simp_all [slotTriple,permute] <;> try omega

theorem first_noncenter_leaf {k:Nat} {p:Perm} {e:Triple} {a b c:Nat}
    (hk:k<16) (he:permute p e=(a,b,c)) (hf:centerFirst (kindPerm p k)=false) :
    a=e.2.2 ∨ b=e.2.2 := by
  have hslot := (checked_index p hk).2.1
  have hs0 := congrArg (fun x:Triple=>x.1) hslot
  have hs1 := congrArg (fun x:Triple=>x.2.1) hslot
  change slots0[kindPerm p k]! = (slotTriple p).1 at hs0
  change slots1[kindPerm p k]! = (slotTriple p).2.1 at hs1
  simp only [centerFirst,hs0,hs1] at hf
  rcases e with ⟨x,y,z⟩
  cases p <;> simp_all [slotTriple,permute] <;> try omega

theorem encoding_step {G:Geometry} {a b c d i j:Nat}
    (h1:Encoding G a b c i) (h2:Encoding G b c d j) (hneq:b≠c)
    (hn:canonical a b c≠canonical b c d) : j∈next[i]! := by
  obtain ⟨hi,hti⟩:=encoding_ids h1
  obtain ⟨hj,htj⟩:=encoding_ids h2
  obtain ⟨k,e,p,hk,rfl,he⟩ := h1.witness
  obtain ⟨l,f,q,hl,rfl,hf⟩ := h2.witness
  let i:=kindPerm p k
  let j:=kindPerm q l
  have hki := (template_tags hk).1
  have hlj := (template_tags hl).1
  have hfi := (checked_index p hki).2.2
  have hfj := (checked_index q hlj).2.2
  have hbi : stateTags1[i]! = G.tag b := congrArg (fun x:Triple=>x.2.1) hti
  have hci : lastTags[i]! = G.tag c := congrArg (fun x:Triple=>x.2.2) hti
  have hbj : firstTags[j]! = G.tag b := congrArg (fun x:Triple=>x.1) htj
  have hcj : stateTags1[j]! = G.tag c := congrArg (fun x:Triple=>x.2.1) htj
  have ne : e≠f := by
    intro ht
    have hc1 : canonical a b c=tripleCanon e := by
      rw [←permute_canon p e,he]
      rfl
    have hc2 : canonical b c d=tripleCanon f := by
      rw [←permute_canon q f,hf]
      rfl
    exact hn (hc1.trans (ht ▸ hc2.symm))
  have hbe : VertexOf b e := (permute_members p e b).1 (he.symm ▸ Or.inr (Or.inl rfl))
  have hce : VertexOf c e := (permute_members p e c).1 (he.symm ▸ Or.inr (Or.inr rfl))
  have hbf : VertexOf b f := (permute_members q f b).1 (hf.symm ▸ Or.inl rfl)
  have hcf : VertexOf c f := (permute_members q f c).1 (hf.symm ▸ Or.inr (Or.inl rfl))
  have backg : (if families[i]! == back && families[j]! == back then coreOverlap i else true)=true := by
    by_cases h: families[i]! == back && families[j]! == back
    · obtain ⟨h1,h2⟩:=Bool.and_eq_true_iff.mp h
      have hiF : kindFamily k=0 := hfi ▸ (beq_iff_eq.mp h1)
      have hjF : kindFamily l=0 := hfj ▸ (beq_iff_eq.mp h2)
      obtain ⟨z,w,s,t,ee,_,hz,hw⟩:=inv_back hk hiF
      obtain ⟨z',w',s',t',ff,_,hz',hw'⟩:=inv_back hl hjF
      have hap : b=G.apex∨c=G.apex := by
        by_cases hba:b=G.apex
        · exact Or.inl hba
        by_cases hca:c=G.apex
        · exact Or.inr hca
        exact False.elim (ne (ee.trans ((backbone_two_unique hz hw hz' hw' (ee ▸ hbe)
          (ff ▸ hbf) (ee ▸ hce) (ff ▸ hcf) hneq hba hca).trans ff.symm)))
      simp only [h,ite_true,coreOverlap,hbi,hci]
      obtain he|he:=hap
      · simp [he,G.apex_tag]
      · simp [he,G.apex_tag]
    · have h' : (families[i]! == back && families[j]! == back)=false :=
        (Bool.eq_false_iff).2 h
      simp [h']
  have plugG : (if families[i]! == plug && families[j]! == plug then centerLast i && centerFirst j else true)=true := by
    by_cases h: families[i]! == plug && families[j]! == plug
    · obtain ⟨h1,h2⟩:=Bool.and_eq_true_iff.mp h
      obtain ⟨u,hu,ee⟩:=inv_plug hk (hfi ▸ beq_iff_eq.mp h1)
      obtain ⟨v,hv,ff⟩:=inv_plug hl (hfj ▸ beq_iff_eq.mp h2)
      have neq:u≠v := by intro X; exact ne (ee.trans (X ▸ ff.symm))
      have ht:=port_share_without_colour hu hv hneq neq (ee ▸ hbe) (ff ▸ hbf) (ee ▸ hce) (ff ▸ hcf)
      simp only [h]
      apply Bool.and_eq_true_iff.mpr
      constructor
      · cases S:centerLast i
        · obtain X|X:=last_noncenter_leaf hki he S
          · exact False.elim (ht.1.1 (by simpa only [ee] using X))
          · exact False.elim (ht.1.2 (by simpa only [ee] using X))
        · rfl
      · cases S:centerFirst j
        · obtain X|X:=first_noncenter_leaf hlj hf S
          · exact False.elim (ht.2.1 (by simpa only [ff] using X))
          · exact False.elim (ht.2.2 (by simpa only [ff] using X))
        · rfl
    · have no:(families[i]! == plug && families[j]! == plug)=false := Bool.eq_false_iff.mpr h
      simp [no]
  have armG : (!(families[i]! == arm && families[j]! == arm))=true := by
    rw [Bool.not_eq_true']
    apply Bool.eq_false_iff.2
    intro h
    obtain ⟨h1,h2⟩:=Bool.and_eq_true_iff.mp h
    obtain ⟨u,hu,g,ee⟩:=inv_arm hk (hfi ▸ beq_iff_eq.mp h1)
    obtain ⟨v,hv,g',ff⟩:=inv_arm hl (hfj ▸ beq_iff_eq.mp h2)
    exact ne (ee.trans ((entrance_two_unique hu hv hneq (ee ▸ hbe) (ff ▸ hbf)
      (ee ▸ hce) (ff ▸ hcf)).trans ff.symm))
  have hubG : (!(families[i]! == hub && families[j]! == hub))=true := by
    rw [Bool.not_eq_true']
    apply Bool.eq_false_iff.2
    intro h
    obtain ⟨h1,h2⟩:=Bool.and_eq_true_iff.mp h
    obtain ⟨u,hu,ee⟩:=inv_hub hk (hfi ▸ beq_iff_eq.mp h1)
    obtain ⟨v,hv,ff⟩:=inv_hub hl (hfj ▸ beq_iff_eq.mp h2)
    exact ne (ee.trans ((hub_two_unique hu hv hneq (ee ▸ hbe) (ff ▸ hbf)
      (ee ▸ hce) (ff ▸ hcf)).trans ff.symm))
  have fanL : (if families[i]! == fan && (families[j]! == fan || families[j]! == hub)
    then centerLast i else true)=true := by
    by_cases h: families[i]! == fan && (families[j]! == fan || families[j]! == hub)
    · simp only [h,ite_true]
      cases hs:centerLast i
      · exfalso
        have hm:=last_noncenter_leaf hki he hs
        obtain ⟨h1,h2⟩:=Bool.and_eq_true_iff.mp h
        obtain ⟨u,hu,v,hv,r,_,ord,ee⟩:=inv_fan hk (hfi ▸ beq_iff_eq.mp h1)
        have hx : b=v.x r∨c=v.x r := by simpa only [ee,fanTri] using hm
        obtain h3|h3:=Bool.or_eq_true_iff.mp h2
        · obtain ⟨u',hu',v',hv',r',_,ord',ff⟩:=inv_fan hl (hfj ▸ beq_iff_eq.mp h3)
          exact ne (ee.trans ((fan_leaf_two_unique hu hv hu' hv' ord ord' hneq
            (ee ▸ hbe) (ee ▸ hce) (ff ▸ hbf) (ff ▸ hcf) hx).trans ff.symm))
        · obtain ⟨u',hu',ff⟩:=inv_hub hl (hfj ▸ beq_iff_eq.mp h3)
          exact fan_leaf_not_hub hu hv hu' ord hneq (ee ▸ hbe) (ee ▸ hce) (ff ▸ hbf) (ff ▸ hcf) hx
      · rfl
    · have h' : (families[i]! == fan && (families[j]! == fan || families[j]! == hub))=false :=
        (Bool.eq_false_iff).2 h
      simp [h']
  have fanR : (if families[j]! == fan && (families[i]! == fan || families[i]! == hub)
    then centerFirst j else true)=true := by
    by_cases h: families[j]! == fan && (families[i]! == fan || families[i]! == hub)
    · simp only [h,ite_true]
      cases hs:centerFirst j
      · exfalso
        have hm:=first_noncenter_leaf hlj hf hs
        obtain ⟨h1,h2⟩:=Bool.and_eq_true_iff.mp h
        obtain ⟨u,hu,v,hv,r,_,ord,ff⟩:=inv_fan hl (hfj ▸ beq_iff_eq.mp h1)
        have hx : b=v.x r∨c=v.x r := by simpa only [ff,fanTri] using hm
        obtain h3|h3:=Bool.or_eq_true_iff.mp h2
        · obtain ⟨u',hu',v',hv',r',_,ord',ee⟩:=inv_fan hk (hfi ▸ beq_iff_eq.mp h3)
          exact ne (ee.trans ((fan_leaf_two_unique hu hv hu' hv' ord ord' hneq
            (ff ▸ hbf) (ff ▸ hcf) (ee ▸ hbe) (ee ▸ hce) hx).symm.trans ff.symm))
        · obtain ⟨u',hu',ee⟩:=inv_hub hk (hfi ▸ beq_iff_eq.mp h3)
          exact fan_leaf_not_hub hu hv hu' ord hneq (ff ▸ hbf) (ff ▸ hcf) (ee ▸ hbe) (ee ▸ hce) hx
      · rfl
    · have h' : (families[j]! == fan && (families[i]! == fan || families[i]! == hub))=false :=
        (Bool.eq_false_iff).2 h
      simp [h']
  apply table_complete hi hj
  change shapeAllowed i j = true
  simp only [shapeAllowed,hbi,hbj,hci,hcj,beq_self_eq_true,backg,plugG,armG,hubG,fanL,fanR,Bool.and_self]

end Hypertree.Portal.Reuse

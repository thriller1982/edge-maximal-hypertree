module

public import ReuseGeom

@[expose] public section

namespace Hypertree.Portal.Reuse
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

def slotTriple (p:Perm) := permute p (0,1,2)
def encodedTag (i:Nat) : Triple := (firstTags[i]!,stateTags1[i]!,lastTags[i]!)
def encodedSlots (i:Nat) : Triple := (slots0[i]!,slots1[i]!,slots2[i]!)

theorem perm_limit (p:Perm) : p.id<6 := by cases p <;> decide

def IndexFacts (p:Perm) (k:Nat) : Prop :=
  (encodedTag (kindPerm p k)=permute p (baseTags[k]!)) ∧
  (encodedSlots (kindPerm p k)=slotTriple p) ∧
  (families[kindPerm p k]! = kindFamily k)

instance (p:Perm) (k:Nat) : Decidable (IndexFacts p k) := by
  unfold IndexFacts
  infer_instance

def idxCheck (p:Perm) (k:Nat) : Bool := decide (IndexFacts p k)

theorem enc_p012_0 : idxCheck .p012 0=true := by decide
theorem enc_p012_1 : idxCheck .p012 1=true := by decide
theorem enc_p012_2 : idxCheck .p012 2=true := by decide
theorem enc_p012_3 : idxCheck .p012 3=true := by decide
theorem enc_p012_4 : idxCheck .p012 4=true := by decide
theorem enc_p012_5 : idxCheck .p012 5=true := by decide
theorem enc_p012_6 : idxCheck .p012 6=true := by decide
theorem enc_p012_7 : idxCheck .p012 7=true := by decide
theorem enc_p012_8 : idxCheck .p012 8=true := by decide
theorem enc_p012_9 : idxCheck .p012 9=true := by decide
theorem enc_p012_10 : idxCheck .p012 10=true := by decide
theorem enc_p012_11 : idxCheck .p012 11=true := by decide
theorem enc_p012_12 : idxCheck .p012 12=true := by decide
theorem enc_p012_13 : idxCheck .p012 13=true := by decide
theorem enc_p012_14 : idxCheck .p012 14=true := by decide
theorem enc_p012_15 : idxCheck .p012 15=true := by decide
theorem enc_p021_0 : idxCheck .p021 0=true := by decide
theorem enc_p021_1 : idxCheck .p021 1=true := by decide
theorem enc_p021_2 : idxCheck .p021 2=true := by decide
theorem enc_p021_3 : idxCheck .p021 3=true := by decide
theorem enc_p021_4 : idxCheck .p021 4=true := by decide
theorem enc_p021_5 : idxCheck .p021 5=true := by decide
theorem enc_p021_6 : idxCheck .p021 6=true := by decide
theorem enc_p021_7 : idxCheck .p021 7=true := by decide
theorem enc_p021_8 : idxCheck .p021 8=true := by decide
theorem enc_p021_9 : idxCheck .p021 9=true := by decide
theorem enc_p021_10 : idxCheck .p021 10=true := by decide
theorem enc_p021_11 : idxCheck .p021 11=true := by decide
theorem enc_p021_12 : idxCheck .p021 12=true := by decide
theorem enc_p021_13 : idxCheck .p021 13=true := by decide
theorem enc_p021_14 : idxCheck .p021 14=true := by decide
theorem enc_p021_15 : idxCheck .p021 15=true := by decide
theorem enc_p102_0 : idxCheck .p102 0=true := by decide
theorem enc_p102_1 : idxCheck .p102 1=true := by decide
theorem enc_p102_2 : idxCheck .p102 2=true := by decide
theorem enc_p102_3 : idxCheck .p102 3=true := by decide
theorem enc_p102_4 : idxCheck .p102 4=true := by decide
theorem enc_p102_5 : idxCheck .p102 5=true := by decide
theorem enc_p102_6 : idxCheck .p102 6=true := by decide
theorem enc_p102_7 : idxCheck .p102 7=true := by decide
theorem enc_p102_8 : idxCheck .p102 8=true := by decide
theorem enc_p102_9 : idxCheck .p102 9=true := by decide
theorem enc_p102_10 : idxCheck .p102 10=true := by decide
theorem enc_p102_11 : idxCheck .p102 11=true := by decide
theorem enc_p102_12 : idxCheck .p102 12=true := by decide
theorem enc_p102_13 : idxCheck .p102 13=true := by decide
theorem enc_p102_14 : idxCheck .p102 14=true := by decide
theorem enc_p102_15 : idxCheck .p102 15=true := by decide
theorem enc_p120_0 : idxCheck .p120 0=true := by decide
theorem enc_p120_1 : idxCheck .p120 1=true := by decide
theorem enc_p120_2 : idxCheck .p120 2=true := by decide
theorem enc_p120_3 : idxCheck .p120 3=true := by decide
theorem enc_p120_4 : idxCheck .p120 4=true := by decide
theorem enc_p120_5 : idxCheck .p120 5=true := by decide
theorem enc_p120_6 : idxCheck .p120 6=true := by decide
theorem enc_p120_7 : idxCheck .p120 7=true := by decide
theorem enc_p120_8 : idxCheck .p120 8=true := by decide
theorem enc_p120_9 : idxCheck .p120 9=true := by decide
theorem enc_p120_10 : idxCheck .p120 10=true := by decide
theorem enc_p120_11 : idxCheck .p120 11=true := by decide
theorem enc_p120_12 : idxCheck .p120 12=true := by decide
theorem enc_p120_13 : idxCheck .p120 13=true := by decide
theorem enc_p120_14 : idxCheck .p120 14=true := by decide
theorem enc_p120_15 : idxCheck .p120 15=true := by decide
theorem enc_p201_0 : idxCheck .p201 0=true := by decide
theorem enc_p201_1 : idxCheck .p201 1=true := by decide
theorem enc_p201_2 : idxCheck .p201 2=true := by decide
theorem enc_p201_3 : idxCheck .p201 3=true := by decide
theorem enc_p201_4 : idxCheck .p201 4=true := by decide
theorem enc_p201_5 : idxCheck .p201 5=true := by decide
theorem enc_p201_6 : idxCheck .p201 6=true := by decide
theorem enc_p201_7 : idxCheck .p201 7=true := by decide
theorem enc_p201_8 : idxCheck .p201 8=true := by decide
theorem enc_p201_9 : idxCheck .p201 9=true := by decide
theorem enc_p201_10 : idxCheck .p201 10=true := by decide
theorem enc_p201_11 : idxCheck .p201 11=true := by decide
theorem enc_p201_12 : idxCheck .p201 12=true := by decide
theorem enc_p201_13 : idxCheck .p201 13=true := by decide
theorem enc_p201_14 : idxCheck .p201 14=true := by decide
theorem enc_p201_15 : idxCheck .p201 15=true := by decide
theorem enc_p210_0 : idxCheck .p210 0=true := by decide
theorem enc_p210_1 : idxCheck .p210 1=true := by decide
theorem enc_p210_2 : idxCheck .p210 2=true := by decide
theorem enc_p210_3 : idxCheck .p210 3=true := by decide
theorem enc_p210_4 : idxCheck .p210 4=true := by decide
theorem enc_p210_5 : idxCheck .p210 5=true := by decide
theorem enc_p210_6 : idxCheck .p210 6=true := by decide
theorem enc_p210_7 : idxCheck .p210 7=true := by decide
theorem enc_p210_8 : idxCheck .p210 8=true := by decide
theorem enc_p210_9 : idxCheck .p210 9=true := by decide
theorem enc_p210_10 : idxCheck .p210 10=true := by decide
theorem enc_p210_11 : idxCheck .p210 11=true := by decide
theorem enc_p210_12 : idxCheck .p210 12=true := by decide
theorem enc_p210_13 : idxCheck .p210 13=true := by decide
theorem enc_p210_14 : idxCheck .p210 14=true := by decide
theorem enc_p210_15 : idxCheck .p210 15=true := by decide

theorem checked_index (p:Perm) {k:Nat} (hk:k<16) : IndexFacts p k := by
  have h : ((List.range 16).all (idxCheck p))=true := by
    cases p
    · change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15].all (idxCheck .p012))=true
      simp only [List.all_cons,List.all_nil,Bool.and_self,enc_p012_0,enc_p012_1,enc_p012_2,enc_p012_3,enc_p012_4,enc_p012_5,enc_p012_6,enc_p012_7,enc_p012_8,enc_p012_9,enc_p012_10,enc_p012_11,enc_p012_12,enc_p012_13,enc_p012_14,enc_p012_15]
    · change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15].all (idxCheck .p021))=true
      simp only [List.all_cons,List.all_nil,Bool.and_self,enc_p021_0,enc_p021_1,enc_p021_2,enc_p021_3,enc_p021_4,enc_p021_5,enc_p021_6,enc_p021_7,enc_p021_8,enc_p021_9,enc_p021_10,enc_p021_11,enc_p021_12,enc_p021_13,enc_p021_14,enc_p021_15]
    · change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15].all (idxCheck .p102))=true
      simp only [List.all_cons,List.all_nil,Bool.and_self,enc_p102_0,enc_p102_1,enc_p102_2,enc_p102_3,enc_p102_4,enc_p102_5,enc_p102_6,enc_p102_7,enc_p102_8,enc_p102_9,enc_p102_10,enc_p102_11,enc_p102_12,enc_p102_13,enc_p102_14,enc_p102_15]
    · change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15].all (idxCheck .p120))=true
      simp only [List.all_cons,List.all_nil,Bool.and_self,enc_p120_0,enc_p120_1,enc_p120_2,enc_p120_3,enc_p120_4,enc_p120_5,enc_p120_6,enc_p120_7,enc_p120_8,enc_p120_9,enc_p120_10,enc_p120_11,enc_p120_12,enc_p120_13,enc_p120_14,enc_p120_15]
    · change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15].all (idxCheck .p201))=true
      simp only [List.all_cons,List.all_nil,Bool.and_self,enc_p201_0,enc_p201_1,enc_p201_2,enc_p201_3,enc_p201_4,enc_p201_5,enc_p201_6,enc_p201_7,enc_p201_8,enc_p201_9,enc_p201_10,enc_p201_11,enc_p201_12,enc_p201_13,enc_p201_14,enc_p201_15]
    · change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15].all (idxCheck .p210))=true
      simp only [List.all_cons,List.all_nil,Bool.and_self,enc_p210_0,enc_p210_1,enc_p210_2,enc_p210_3,enc_p210_4,enc_p210_5,enc_p210_6,enc_p210_7,enc_p210_8,enc_p210_9,enc_p210_10,enc_p210_11,enc_p210_12,enc_p210_13,enc_p210_14,enc_p210_15]
  exact of_decide_eq_true (List.all_eq_true.mp h k (List.mem_range.mpr hk))

theorem template_distinct {G:Geometry} {k:Nat} {e:Triple} (h:Temp G k e) :
    slotSafe e := by
  cases h with
  | backbone s t hc hz hw =>
    have ha:=G.apex_tag
    change Distinct _ _ _
    unfold Distinct
    repeat' constructor
    all_goals
      intro he
      have eq := congrArg G.tag he
      simp only [ha,hz,hw] at eq
      simp only [zt,wt] at eq
      have hs:=bit_lt s
      have ht:=bit_lt t
      omega
  | port p hp =>
    obtain ⟨hz,hw,hq⟩:=G.port_tag _ hp
    change Distinct _ _ _
    unfold Distinct
    repeat' constructor
    all_goals
      intro he
      have eq:=congrArg G.tag he
      simp only [hz,hw,hq] at eq
      simp only [qt,zt,wt] at eq
      omega
  | entrance h f hh =>
    have h1:=ifaceTag G h hh f
    have h2:=hqTag G h hh f
    have h3:=oldTag_of G h hh f
    change Distinct _ _ _
    unfold Distinct
    repeat' constructor
    all_goals
      intro he
      have eq:=congrArg G.tag he
      simp only [h1,h2,h3] at eq
      simp only [qt,zt,wt,ot] at eq
      have hs:=bit_lt h.s
      have hf:=bit_lt f
      cases hb : h.s <;> cases f <;> simp [hb,bit,ot,zt,wt,qt] at eq
  | center h hh =>
    obtain ⟨ha,hb⟩:=G.hub_tag h hh
    have hq:=hqTag G h hh false
    change G.tag h.p0.q=qt h.s at hq
    change Distinct _ _ _
    unfold Distinct
    repeat' constructor
    all_goals
      intro he
      have eq:=congrArg G.tag he
      simp only [ha,hb,hq] at eq
      cases hs:h.s <;> simp [qt,ot,bit,hs] at eq
  | leaf h k f hh hk hs hl =>
    have ha:=oldTag_of G h hh false
    have hb:=oldTag_of G h hh true
    have ownA:=G.hubOwner h hh false
    have ownB:=G.hubOwner h hh true
    have ownL:=G.hubOwner k hk f
    change Distinct (h.x false) (h.x true) (k.x f)
    constructor
    · intro he
      have eq:=congrArg G.tag he
      rw [ha,hb] at eq
      simp [ot,bit] at eq
    constructor
    · intro he
      have eq:=congrArg G.owner he
      rw [ownA,ownL] at eq
      omega
    · intro he
      have eq:=congrArg G.owner he
      rw [ownB,ownL] at eq
      omega

structure Encoding (G:Geometry) (a b c i:Nat) : Prop where
  witness : ∃ k e p, Temp G k e ∧ i=kindPerm p k ∧ permute p e=(a,b,c)

theorem encoding_exists {G:Geometry} {a b c:Nat} (hc:Distinct a b c)
    (hh:∃ k e,Temp G k e ∧ canonical a b c=tripleCanon e) :
    ∃ i, Encoding G a b c i := by
  obtain ⟨k,e,ht,he⟩:=hh
  obtain ⟨p,hp⟩:=perm_exists (template_distinct ht) hc he
  exact ⟨kindPerm p k,⟨k,e,p,ht,rfl,hp⟩⟩

theorem encoding_ids {G:Geometry} {a b c i:Nat} (enc:Encoding G a b c i) :
    i<totalStates ∧ encodedTag i=(G.tag a,G.tag b,G.tag c) := by
  obtain ⟨k,e,p,ht,hi,hp⟩:=enc.witness
  subst i
  obtain ⟨hk,htags⟩:=template_tags ht
  have hk1:=checked_index p hk
  have hp1:=perm_limit p
  constructor
  · change 6*k+p.id<96
    omega
  · rw [hk1.1,←htags,←permute_tag,hp]
    rfl

theorem kind_injective {k l:Nat} {p q:Perm} (he:kindPerm p k=kindPerm q l) :
    k=l ∧ p=q := by
  have hp:=perm_limit p
  have hq:=perm_limit q
  unfold kindPerm at he
  have hk:k=l := by omega
  have hpid:p.id=q.id := by omega
  exact ⟨hk,by cases p <;> cases q <;> first | rfl | simp [Perm.id] at hpid⟩

theorem encoding_fixed {G:Geometry} {a b c k:Nat} {p:Perm}
    (he:Encoding G a b c (kindPerm p k)) :
    ∃ e, Temp G k e ∧ permute p e=(a,b,c) := by
  obtain ⟨j,e,s,ht,hij,hp⟩:= he.witness
  obtain ⟨rfl,rfl⟩:=kind_injective hij
  exact ⟨e,ht,hp⟩

end Hypertree.Portal.Reuse

module

public import GenPortSkeleton

@[expose] public section

namespace Hypertree.Portal.APSupply

theorem no_old_gadget_port {X:APSet} {r e:Nat} {B:r≤deckWidth X*deckSize X} {p:PInfo}
    (H:p∈(denseDeck X r e B).ports) {a:Nat} (A:a<4*r) :
    a≠p.z ∧ a≠p.w ∧ a≠p.q := by
  have ⟨h1,h2,h3⟩:=denseDeck_port_limits B H
  exact ⟨by have T:=h1.1; omega,by have T:=h2.1; omega,by have T:=h3.1; omega⟩

theorem denseDeck_port_of_oldNeighbor {X:APSet} {r e a c:Nat} (B:r≤deckWidth X*deckSize X)
    (A:a<4*r) (C:4*r≤c) (H:Shadow (skeleton X r e B) c a) :
    ∃ h∈(denseDeck X r e B).hubs, ∃ f, a=h.x f ∧ AtPort (h.p f) c := by
  obtain ⟨y,he⟩:=H
  obtain ⟨k,t,ht,eq⟩:=(skeleton_mem B).mp he.2
  have as:=vertex_exhausts (template_distinct ht) rfl (vertex_of_canon_mid eq)
  have cs:=vertex_exhausts (template_distinct ht) rfl (vertex_of_canon_left eq)
  cases ht with
  | backbone s u hc hs hu =>
    have v0:4*r≤(denseDeck X r e B).apex := (denseDeck_apex_limits B).1
    obtain ⟨z,w,zw,rfl,rfl⟩:=(denseDeck_cell_mem B).mp hc
    obtain ⟨hz,hw⟩:=deck_cell_labels (e:=e) zw
    have v1:4*r≤DeckLabel X r e z := (dense_port_limits hz).1
    have v2:4*r≤DeckLabel X r e w := (dense_port_limits hw).1
    rcases as with E|E|E <;> simp only [] at E <;> omega
  | port p hp =>
    obtain ⟨nz,nw,nq⟩:=no_old_gadget_port hp A
    exact False.elim (as.elim nz (fun z=>z.elim nw nq))
  | entrance h f hh =>
    have L:=denseDeck_hub_port_limits B hh f
    have D:=denseDeck_old_index B hh f
    have aeq : a=h.x f := by
      rcases as with eq|eq|eq
      · have H:=L.1.1
        change a=iface (h.p f) at eq; omega
      · have H:=L.2.1
        change a=(h.p f).q at eq; omega
      · exact eq
    refine ⟨h,hh,f,aeq,?_⟩
    rcases cs with E|E|E
    · change c=iface (h.p f) at E
      unfold iface at E
      cases S:(h.p f).s <;> simp [S] at E
      · exact Or.inr (Or.inl E)
      · exact Or.inl E
    · exact Or.inr (Or.inr E)
    · change c=h.x f at E
      omega
  | center h hh =>
    have L:=denseDeck_hub_port_limits B hh false
    have La:=denseDeck_old_index B hh false
    have Lb:=denseDeck_old_index B hh true
    have Cq:c=h.p0.q := by
      rcases cs with eq|eq|eq
      · exact eq
      · change c=h.x false at eq; omega
      · change c=h.x true at eq; omega
    rcases as with eq|eq|eq
    · have N:=L.2.1
      change a=(h.p false).q at eq
      omega
    · exact ⟨h,hh,false,eq,Or.inr (Or.inr Cq)⟩
    · exact ⟨h,hh,true,eq,Or.inr (Or.inr
        (Cq.trans (((denseDeck X r e B).hub_port h hh true).2.2).symm))⟩
  | leaf h k f hh hk _ _ =>
    have L0:=denseDeck_old_index B hh false
    have L1:=denseDeck_old_index B hh true
    have L2:=denseDeck_old_index B hk f
    rcases cs with eq|eq|eq
    · change c=h.x false at eq; omega
    · change c=h.x true at eq; omega
    · change c=k.x f at eq; omega

theorem oldNeighbor_role {X:APSet} {r e a c:Nat} (B:r≤deckWidth X*deckSize X)
    (A:a<4*r) (C:4*r≤c) (H:Shadow (skeleton X r e B) c a) :
    ∃ h∈(denseDeck X r e B).hubs, ∃ f b, a=h.x f ∧ RoleWitness b (h.p f) c := by
  obtain ⟨h,hh,f,ha,hc⟩:=denseDeck_port_of_oldNeighbor B A C H
  rcases hc with e|e|e
  · exact ⟨h,hh,f,.Z,ha,e⟩
  · exact ⟨h,hh,f,.W,ha,e⟩
  · exact ⟨h,hh,f,.Q,ha,e⟩

theorem exists_degree_witness {X:APSet} {r e a c:Nat} (B:r≤deckWidth X*deckSize X)
    (A:a<4*r) (C:4*r≤c) (H:Shadow (skeleton X r e B) c a) :
    Nonempty (DegreeWitness (denseDeck X r e B) a c) := by
  obtain ⟨h,hh,f,b,E,H⟩:=oldNeighbor_role B A C H
  exact ⟨⟨h,hh,f,b,E,H⟩⟩

theorem portDigit_mem {X:APSet} {p:PInfo} (H:p∈deckPorts X) : portDigit p∈expandedDigits X := by
  obtain ⟨s,q,d,_,_,hd,rfl⟩:=mem_deck.mp H
  rwa [Hypertree.Portal.portDigit_value]

theorem arbitrary_port_shares {X:APSet} {p q:PInfo} {c:Nat}
    (P:p∈deckPorts X) (Q:q∈deckPorts X) (hp:AtPort p c) (hq:AtPort q c)
    (E:portDigit p=portDigit q) : p=q := by
  obtain ⟨s,a,d,A,_,hd,rfl⟩:=mem_deck.mp P
  obtain ⟨t,b,f,B,_,hf,rfl⟩:=mem_deck.mp Q
  rw [Hypertree.Portal.portDigit_value,Hypertree.Portal.portDigit_value] at E
  subst f
  have Bound:=digit_lt hd
  have tags1 : labTag (deckPort s a d).z=zt s ∧ labTag (deckPort s a d).w=wt s
      ∧ labTag (deckPort s a d).q=qt s :=
    ⟨lab_tag (zt_lt _),lab_tag (wt_lt _),lab_tag (qt_lt _)⟩
  have tags2 : labTag (deckPort t b d).z=zt t ∧ labTag (deckPort t b d).w=wt t
      ∧ labTag (deckPort t b d).q=qt t :=
    ⟨lab_tag (zt_lt _),lab_tag (wt_lt _),lab_tag (qt_lt _)⟩
  have negZW : ∀ g h, zt g≠wt h := by intro g h; cases g <;> cases h <;> decide
  have negZQ : ∀ g h, zt g≠qt h := by intro g h; cases g <;> cases h <;> decide
  have negWQ : ∀ g h, wt g≠qt h := by intro g h; cases g <;> cases h <;> decide
  rcases hp with H1|H1|H1 <;> rcases hq with H2|H2|H2
  · obtain ⟨rfl,Z⟩ := zcoord (H1.symm.trans H2)
    have eq:a=b := by omega
    rw [eq]
  · exact False.elim (negZW s t (tags1.1.symm.trans ((congrArg labTag (H1.symm.trans H2)).trans tags2.2.1)))
  · exact False.elim (negZQ s t (tags1.1.symm.trans ((congrArg labTag (H1.symm.trans H2)).trans tags2.2.2)))
  · exact False.elim (negZW t s (tags2.1.symm.trans ((congrArg labTag (H2.symm.trans H1)).trans tags1.2.1)))
  · obtain ⟨rfl,Z⟩ := wcoord (H1.symm.trans H2)
    have eq:a=b := by omega
    rw [eq]
  · exact False.elim (negWQ s t (tags1.2.1.symm.trans ((congrArg labTag (H1.symm.trans H2)).trans tags2.2.2)))
  · exact False.elim (negZQ t s (tags2.1.symm.trans ((congrArg labTag (H2.symm.trans H1)).trans tags1.2.2)))
  · exact False.elim (negWQ t s (tags2.2.1.symm.trans ((congrArg labTag (H2.symm.trans H1)).trans tags1.2.2)))
  · obtain ⟨rfl,rfl⟩ := qcoord (H1.symm.trans H2)
    rfl

theorem denseDegree_exact {X:APSet} {r e:Nat} (B:r≤deckWidth X*deckSize X) :
    OldDegreeBound (4*r) (PortalCount X e) (2*deckSize X) (skeleton X r e B) := by
  classical
  intro c C BC
  let L:=oldNeighbors (4*r) (skeleton X r e B) c
  let O:=oldLabels r
  let P:=portalLabels (deckWidth X) e
  let W (a:Nat) (m:a∈L) : DegreeWitness (denseDeck X r e B) a c :=
    Classical.choice (exists_degree_witness B (mem_oldNeighbors.mp m).1 C (mem_oldNeighbors.mp m).2)
  let S:=sparseLabel O P
  let F (a:Nat) : Nat := if h:a∈L then portDigit (mapPort S ((W a h).h.p (W a h).f)) else 0
  have recover : ∀ a (ha:a∈L), ∃ p∈deckPorts X,
      (W a ha).h.p (W a ha).f=mapPort (DeckLabel X r e) p ∧
      F a=portDigit p ∧ AtPort p (S c) := by
    intro a ha
    have hP:=((denseDeck X r e B).hub_port (W a ha).h (W a ha).h_mem (W a ha).f).1
    obtain ⟨p,hp,eq⟩:=(denseDeck_port_mem B).mp hP
    have T:=atPort_of_role (W a ha).portal
    rw [eq] at T
    refine ⟨p,hp,eq,?_,atPort_unmap (sparse_dense O P) T⟩
    unfold F
    rw [dite_eq_left ha,eq,unmap_port (sparse_dense O P)]
  have good : ∀ a∈L,F a∈expandedDigits X := by
    intro a ha
    obtain ⟨p,hp,_,eq,_⟩:=recover a ha
    rw [eq]
    exact portDigit_mem hp
  have injection : ∀ a∈L,∀ b∈L,F a=F b→a=b := by
    intro a ha b hb E
    obtain ⟨p,hp,e1,e2,e3⟩:=recover a ha
    obtain ⟨q,hq,f1,f2,f3⟩:=recover b hb
    have DEq:=arbitrary_port_shares hp hq e3 f3 (e2.symm.trans (E.trans f2))
    have EQ : (W a ha).h.p (W a ha).f=(W b hb).h.p (W b hb).f :=
      e1.trans ((congrArg _ DEq).trans f1.symm)
    obtain ⟨hs,fs⟩:=((denseDeck X r e B).port_unique _ (W a ha).h_mem _ (W b hb).h_mem _ _ EQ)
    rw [(W a ha).old,(W b hb).old,hs,fs]
  have nd : L.Nodup := (List.nodup_range (n := _)).filter _
  have ndF : (L.map F).Nodup := List.pairwise_map.mpr
    (nd.imp_of_mem (fun a b hne e=>hne (injection _ a _ b e)))
  have len := length_le_mem (L.map F) (expandedDigits X) ndF (by
    intro k hk
    obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hk
    exact good a ha)
  simpa [L,digit_card] using len


end Hypertree.Portal.APSupply

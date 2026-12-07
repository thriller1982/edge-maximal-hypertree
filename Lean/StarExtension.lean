module

public import ModelAudit

@[expose] public section

namespace Hypertree

def Separate (H K:List Triple) : Prop := ∀ a b, Shadow H a b → ¬Shadow K a b

theorem valid_in_one {H K:List Triple} (dis:Separate H K)
    {s:List Nat} (h:validWindows (H++K) s) :
    validWindows H s ∨ validWindows K s := by
  induction s with
  | nil => exact Or.inl True.intro
  | cons a t ih =>
    cases t with
    | nil => exact Or.inl True.intro
    | cons b t =>
      cases t with
      | nil => exact Or.inl True.intro
      | cons c t =>
        have hhead : Has H a b c ∨ Has K a b c := by
          obtain hh|hh := List.mem_append.mp h.1.2
          · exact Or.inl ⟨h.1.1,hh⟩
          · exact Or.inr ⟨h.1.1,hh⟩
        have hrest := ih h.2
        cases t with
        | nil =>
          obtain hh|hh := hhead
          · exact Or.inl ⟨hh,True.intro⟩
          · exact Or.inr ⟨hh,True.intro⟩
        | cons d t =>
          obtain hh|hh:=hhead <;> obtain hr|hr:=hrest
          · exact Or.inl ⟨hh,hr⟩
          · exact False.elim (dis b c ⟨a,has_rotate hh⟩ ⟨d,hr.1⟩)
          · exact False.elim (dis b c ⟨d,hr.1⟩ ⟨a,has_rotate hh⟩)
          · exact Or.inr ⟨hh,hr⟩

theorem cycleFree_append {H K:List Triple} (dis:Separate H K)
    (hH:CycleFree H) (hK:CycleFree K) :
    CycleFree (H++K) := by
  intro x s h
  obtain hh|hh:=valid_in_one dis h.2.1
  · exact hH x s ⟨h.1,hh,h.2.2⟩
  · exact hK x s ⟨h.1,hh,h.2.2⟩

def outerStar (n:Nat) : List Triple := (List.range n).map (fun x=>(x,n,n+1))

theorem outerStar_iff {n:Nat} {e:Triple} :
    e∈outerStar n ↔ ∃ x<n,e=(x,n,n+1) := by
  simp [outerStar]
  constructor
  · rintro ⟨x,hx,he⟩; exact ⟨x,hx,he.symm⟩
  · rintro ⟨x,hx,he⟩; exact ⟨x,hx,he.symm⟩

theorem outerStar_nodup (n:Nat) : (outerStar n).Nodup := by
  have h (L:List Nat) (nd:L.Nodup) : (L.map (fun x=>(x,n,n+1))).Nodup := by
    induction L with
    | nil => simp
    | cons a l ih =>
      obtain ⟨hh,hl⟩ := List.nodup_cons.mp nd
      apply List.nodup_cons.mpr
      refine ⟨?_,ih hl⟩
      intro hm
      obtain ⟨z,hz,he⟩ := List.mem_map.mp hm
      have hza : z=a := congrArg Prod.fst he
      exact hh (hza ▸ hz)
  exact h _ (List.nodup_range (n := n))

theorem wellFormed_star_append {H:List Triple} {n:Nat} (h:WellFormed n H) :
    WellFormed (n+2) (H++outerStar n) := by
  constructor
  · simp only [List.Nodup,List.pairwise_append]
    refine ⟨h.1,outerStar_nodup n,?_⟩
    intro a ha b hb he
    obtain ⟨x,hx,he'⟩ := outerStar_iff.mp hb
    rw [he,he'] at ha
    have ht := (h.2 _ ha).2.2
    change n+1<n at ht
    omega
  · intro a ha
    obtain hh|hh := List.mem_append.mp ha
    · obtain ⟨h1,h2,h3⟩:=h.2 _ hh
      exact ⟨h1,h2,by omega⟩
    · obtain ⟨x,hx,rfl⟩ := outerStar_iff.mp hh
      change x<n ∧ n<n+1 ∧ n+1<n+2
      exact ⟨hx,by omega,by omega⟩

theorem star_has_at_most_one_old {n a b c:Nat} (h:Has (outerStar n) a b c) :
    ¬(a<n ∧ b<n) := by
  intro ⟨ha,hb⟩
  obtain ⟨x,hx,he⟩ := outerStar_iff.mp h.2
  have h1 := vertex_of_canon_left he
  have h2 := vertex_of_canon_mid he
  simp only [VertexOf] at h1 h2
  obtain ⟨h3,_,_⟩ := h.1
  omega

theorem shadow_separate_star {H:List Triple} {n:Nat} (h:WellFormed n H) :
    Separate H (outerStar n) := by
  intro a b ⟨c,hc⟩ ⟨d,hd⟩
  have hs := has_vertices_bounded h hc
  exact star_has_at_most_one_old hd ⟨hs.1,hs.2.1⟩

theorem adjacent_star_central {n a b c d:Nat} (left:Has (outerStar n) a b c)
    (right:Has (outerStar n) b c d)
    (hne:canonical a b c ≠ canonical b c d) :
    (b=n∨b=n+1) ∧ (c=n∨c=n+1) := by
  obtain ⟨x,hx,ex⟩ := outerStar_iff.mp left.2
  obtain ⟨y,hy,ey⟩ := outerStar_iff.mp right.2
  have ne : x≠y := by
    intro h
    subst y
    exact hne (ex.trans ey.symm)
  have hb := vertex_of_canon_mid ex
  have hb' := vertex_of_canon_left ey
  have hc := vertex_of_canon_right ex
  have hc' := vertex_of_canon_mid ey
  simp only [VertexOf] at hb hb' hc hc'
  constructor <;> omega

theorem star_no_three {n:Nat} {s:List Nat} (h:validWindows (outerStar n) s)
    (nd:(windows s).Nodup) : (windows s).length≤2 := by
  cases s with
  | nil => simp [windows]
  | cons a s =>
    cases s with
    | nil => simp [windows]
    | cons b s =>
      cases s with
      | nil => simp [windows]
      | cons c s =>
        cases s with
        | nil => simp [windows]
        | cons d s =>
          cases s with
          | nil => simp [windows]
          | cons e s =>
            have hL : canonical a b c ≠ canonical b c d := by
              intro hh
              exact (List.nodup_cons.mp nd).1 (List.mem_cons.mpr (Or.inl hh))
            have hR : canonical b c d ≠ canonical c d e := by
              intro hh
              exact (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1
                (List.mem_cons.mpr (Or.inl hh))
            have ⟨hb,hc⟩:=adjacent_star_central h.1 h.2.1 hL
            have ⟨_,hd⟩:=adjacent_star_central h.2.1 h.2.2.1 hR
            obtain ⟨ne1,ne2,ne3⟩:=h.2.1.1
            omega

theorem cycleFree_outerStar (n:Nat) : CycleFree (outerStar n) := by
  intro x s h
  have h1 := star_no_three h.2.1 h.2.2
  have h2 := three_windows_if_cycle h
  change 3≤(windows (x::(s++[x]))).length at h2
  omega

theorem outer_has {n a:Nat} (ha:a<n) : Has (outerStar n) a n (n+1) := by
  refine ⟨⟨by omega,by omega,by omega⟩,?_⟩
  rw [canon_sorted ha (by omega)]
  exact outerStar_iff.mpr ⟨a,ha,rfl⟩

theorem outer_single_chain {n a:Nat} (ha:a<n) :
    Trail (outerStar n) [a,n,n+1] ∧ [a,n,n+1].head? ≠ [a,n,n+1].getLast? ∧
      ∀ v∈[a,n,n+1], v<n+2 := by
  refine ⟨⟨by simp,⟨outer_has ha,True.intro⟩,by simp [windows]⟩,?_,?_⟩
  · simp
    omega
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    omega

theorem outer_double_chain {n a b:Nat} (ha:a<n) (hb:b<n) (hn:a≠b) :
    Trail (outerStar n) [a,n,n+1,b] ∧ [a,n,n+1,b].head? ≠ [a,n,n+1,b].getLast? ∧
      ∀ v∈[a,n,n+1,b], v<n+2 := by
  refine ⟨⟨by simp,⟨outer_has ha,has_rotate (outer_has hb),True.intro⟩,?_⟩,?_,?_⟩
  · have h1 : canonical a n (n+1)=(a,n,n+1) := canon_sorted ha (by omega)
    have h2 : canonical n (n+1) b=(b,n,n+1) :=
      (canon_rotate b n (n+1)).symm.trans (canon_sorted hb (by omega))
    simp [windows,h1,h2,hn]
  · simpa using hn
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    omega

theorem outerStar_chainConnected {n:Nat} (hn:0<n) : ChainConnected (n+2) (outerStar n) := by
  intro a b ha hb hab
  by_cases ha':a<n
  · by_cases hb':b<n
    · obtain ⟨h1,h2,h3⟩ := outer_double_chain ha' hb' hab
      exact ⟨[a,n,n+1,b],h1,h2,by simp,by simp,h3⟩
    · have hh : b=n∨b=n+1 := by omega
      obtain ⟨h1,h2,h3⟩ := outer_single_chain ha'
      exact ⟨[a,n,n+1],h1,h2,by simp,by simp [hh],h3⟩
  · have hh : a=n∨a=n+1 := by omega
    by_cases hb':b<n
    · obtain ⟨h1,h2,h3⟩ := outer_single_chain hb'
      exact ⟨[b,n,n+1],h1,h2,by simp [hh],by simp,h3⟩
    · have hh' : b=n∨b=n+1 := by omega
      obtain ⟨h1,h2,h3⟩ := outer_single_chain hn
      exact ⟨[0,n,n+1],h1,h2,by simp [hh],by simp [hh'],h3⟩

theorem swap_has_tail {H:List Triple} {a b c:Nat} (h:Has H a b c) :
    Has H a c b := has_rev (has_rotate h)

theorem outerStar_closes {n a b c f:Nat} {K:List Triple}
    (hab:a<b) (hb:b<n) (fresh:(c=n∧f=n+1)∨(c=n+1∧f=n))
    (sub:∀ e∈outerStar n,e∈K) (hn: (a,b,c)∈K) :
    Semicycle K a [f,c,b] := by
  have ha:a<n := by omega
  have hbc:b<c := by omega
  have haW : Has K a f c := by
    obtain ⟨hx,hy⟩|⟨hx,hy⟩:=fresh <;> subst c <;> subst f
    · exact has_sub (swap_has_tail (outer_has ha)) sub
    · exact has_sub (outer_has ha) sub
  have hbW : Has K f c b := by
    obtain ⟨hx,hy⟩|⟨hx,hy⟩:=fresh <;> subst c <;> subst f
    · exact has_rotate (has_sub (swap_has_tail (outer_has hb)) sub)
    · exact has_rotate (has_sub (outer_has hb) sub)
  have hcW : Has K c b a := by
    have h : Has K a b c := ⟨⟨by omega,by omega,by omega⟩,(canon_sorted hab hbc).symm ▸ hn⟩
    exact has_rev h
  have h1 : canonical a f c=(a,n,n+1) := by
    obtain ⟨hx,hy⟩|⟨hx,hy⟩:=fresh <;> subst c <;> subst f
    · rw [canon_rev a (n+1) n,←canon_rotate a n (n+1)]
      exact canon_sorted ha (by omega)
    · exact canon_sorted ha (by omega)
  have h2 : canonical f c b=(b,n,n+1) := by
    obtain ⟨hx,hy⟩|⟨hx,hy⟩:=fresh <;> subst c <;> subst f
    · rw [canon_rev]
      exact canon_sorted hb (by omega)
    · rw [←canon_rotate b n (n+1)]
      exact canon_sorted hb (by omega)
  have h3 : canonical c b a=(a,b,c) := (canon_rev c b a).trans (canon_sorted hab hbc)
  refine ⟨by simp,⟨haW,hbW,hcW,True.intro⟩,?_⟩
  simp [windows,h1,h2,h3,show b≠n by omega,show n≠b by omega,show a≠b by omega,show b≠a by omega]

theorem outerStar_length (n:Nat) : (outerStar n).length=n := by simp [outerStar]

/-- Any semicycle-saturated system can be converted to an edge-maximal
    hypertree by two new vertices and one new edge per original vertex. -/
theorem saturated_add_star {H:List Triple} {n:Nat}
    (hn:0<n) (h:SemicycleSaturated n H) :
    EdgeMaximal (n+2) (H++outerStar n) ∧ (H++outerStar n).length=H.length+n := by
  have hw:=wellFormed_star_append h.1
  have hs:=shadow_separate_star h.1
  have hc := cycleFree_append hs h.2.1 (cycleFree_outerStar n)
  have hconn := chainConnected_monotone (outerStar_chainConnected hn)
    (fun e he=>List.mem_append.mpr (Or.inr he) : ∀ e∈outerStar n,e∈H++outerStar n)
  refine ⟨⟨hw,hconn,hc,?_⟩,by simp [outerStar_length]⟩
  intro a b c hab hbc hcn hm
  let K:=(a,b,c)::(H++outerStar n)
  have hwK : WellFormed (n+2) K := by
    constructor
    · exact List.nodup_cons.mpr ⟨hm,hw.1⟩
    · intro e he
      obtain rfl|he := List.mem_cons.mp he
      · exact ⟨hab,hbc,hcn⟩
      · exact hw.2 _ he
  suffices hh : ∃ x s, Semicycle K x s by
    obtain ⟨x,s,hcyc⟩:=hh
    exact ⟨x,s,hcyc,(semicycle_bounds_automatic hwK hcyc).1,(semicycle_bounds_automatic hwK hcyc).2⟩
  by_cases hco:c<n
  · obtain ⟨x,s,hcyc,_,_⟩ := h.2.2 a b c hab hbc hco
      (fun hh=>hm (List.mem_append.mpr (Or.inl hh)))
    have hv := validWindows_mono hcyc.2.1 (K:=K) (by
      intro e he
      obtain rfl|he:=List.mem_cons.mp he
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl he)))
    exact ⟨x,s,hcyc.1,hv,hcyc.2.2⟩
  · by_cases hbo:b<n
    · have hh:c=n∨c=n+1 := by omega
      have hsK : ∀ e∈outerStar n,e∈K :=
        fun e he=>List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr he))
      obtain he|he:=hh <;> subst c
      · exact ⟨a,[n+1,n,b],outerStar_closes hab hbo (Or.inl ⟨rfl,rfl⟩) hsK
        (List.mem_cons_self)⟩
      · exact ⟨a,[n,n+1,b],outerStar_closes hab hbo (Or.inr ⟨rfl,rfl⟩) hsK
        (List.mem_cons_self)⟩
    · have hb':b=n := by omega
      have hc':c=n+1 := by omega
      have ha:a<n:=by omega
      exact False.elim (hm (List.mem_append.mpr (Or.inr (outerStar_iff.mpr ⟨a,ha,by simp [hb',hc']⟩))))

end Hypertree

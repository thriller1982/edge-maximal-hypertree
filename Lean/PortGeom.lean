module

public import PortTransfer

@[expose] public section

namespace Hypertree.Portal

def bit (b:Bool) : Nat := if b then 1 else 0
def ot (s e:Bool) := 2*bit s+bit e
def qt (s:Bool) := 4+bit s
def wt (s:Bool) := 7+bit s
def zt (s:Bool) := 9+bit s

structure PInfo where
  s : Bool
  z : Nat
  w : Nat
  q : Nat
  deriving DecidableEq

structure HInfo where
  s : Bool
  id : Nat
  a : Nat
  b : Nat
  p0 : PInfo
  p1 : PInfo
  deriving DecidableEq

def HInfo.p (h:HInfo) (f:Bool) := if f then h.p1 else h.p0
def HInfo.x (h:HInfo) (f:Bool) := if f then h.b else h.a

def iface (p:PInfo) : Nat := if p.s then p.z else p.w

structure Geometry where
  tag : Nat→Nat
  owner : Nat→Nat
  apex : Nat
  apex_tag : tag apex=6
  cell : Nat→Nat→Prop
  ports : List PInfo
  hubs : List HInfo
  cell_tag : ∀ z w, cell z w → (∃ s, tag z=zt s) ∧ (∃ s, tag w=wt s)
  port_tag : ∀ p∈ports, tag p.z=zt p.s ∧ tag p.w=wt p.s ∧ tag p.q=qt p.s
  hub_tag : ∀ h∈hubs, tag h.a=ot h.s false ∧ tag h.b=ot h.s true
  match0 : ∀ p∈ports,∀ u∈ports, p.z=u.z → p.w=u.w → p=u
  matchZ : ∀ p∈ports,∀ u∈ports, p.z=u.z → p.q=u.q → p=u
  matchW : ∀ p∈ports,∀ u∈ports, p.w=u.w → p.q=u.q → p=u
  induced : ∀ p∈ports,∀ u∈ports,p.s=u.s → p.q=u.q → p≠u → ¬cell p.z u.w
  hub_port : ∀ h∈hubs,∀ f, h.p f∈ports ∧ (h.p f).s=h.s ∧ (h.p f).q=h.p0.q
  hubOwner : ∀ h∈hubs,∀ f, owner (h.x f)=h.id
  id_unique : ∀ h∈hubs,∀ h'∈hubs, h.id=h'.id→h=h'
  port_unique : ∀ h∈hubs,∀ h'∈hubs,∀ f f', h.p f=h'.p f'→h=h'∧f=f'
  both_z : ∀ h∈hubs,h.p0.z≠h.p1.z
  both_w : ∀ h∈hubs,h.p0.w≠h.p1.w

inductive Temp (G:Geometry) : Nat→Triple→Prop where
  | backbone {z w:Nat} (s t:Bool) :
      G.cell z w → G.tag z=zt s → G.tag w=wt t →
        Temp G (2*bit s+bit t) (G.apex,z,w)
  | port (p:PInfo) : p∈G.ports → Temp G (4+bit p.s) (p.z,p.w,p.q)
  | entrance (h:HInfo) (f:Bool) : h∈G.hubs →
      Temp G (6+2*bit h.s+bit f) (iface (h.p f),(h.p f).q,h.x f)
  | center (h:HInfo) : h∈G.hubs → Temp G (10+bit h.s) (h.p0.q,h.a,h.b)
  | leaf (h k:HInfo) (f:Bool) : h∈G.hubs → k∈G.hubs → h.s=k.s → h.id<k.id →
      Temp G (12+2*bit h.s+bit f) (h.a,h.b,k.x f)

inductive Perm where
  | p012 | p021 | p102 | p120 | p201 | p210
  deriving DecidableEq, Repr
def Perm.id : Perm→Nat
  | .p012=>0 | .p021=>1 | .p102=>2 | .p120=>3 | .p201=>4 | .p210=>5
def permute : Perm→Triple→Triple
  | .p012,e => e
  | .p021,(a,b,c) => (a,c,b)
  | .p102,(a,b,c) => (b,a,c)
  | .p120,(a,b,c) => (b,c,a)
  | .p201,(a,b,c) => (c,a,b)
  | .p210,(a,b,c) => (c,b,a)

def tagTriple (tag:Nat→Nat) (e:Triple) : Triple := (tag e.1,tag e.2.1,tag e.2.2)
def tripleCanon (e:Triple) : Triple := canonical e.1 e.2.1 e.2.2
def slotSafe (e:Triple) : Prop := Distinct e.1 e.2.1 e.2.2

theorem permute_canon (p:Perm) (e:Triple) :
    tripleCanon (permute p e)=tripleCanon e := by
  rcases e with ⟨a,b,c⟩
  cases p
  · rfl
  · exact (canon_swap a c b).trans (canon_rotate c a b)
  · exact canon_swap b a c
  · exact (canon_rotate a b c).symm
  · exact canon_rotate c a b
  · exact canon_rev c b a

theorem permute_tag (p:Perm) (e:Triple) (f:Nat→Nat) :
    tagTriple f (permute p e)=permute p (tagTriple f e) := by
  rcases e with ⟨a,b,c⟩
  cases p <;> rfl

theorem permute_members (p:Perm) (e:Triple) (x:Nat) :
    VertexOf x (permute p e) ↔ VertexOf x e := by
  rcases e with ⟨a,b,c⟩
  cases p <;> simp [VertexOf,permute] <;> omega

theorem perm_exists {a b c:Nat} {e:Triple} (hs:slotSafe e) (hc:Distinct a b c)
    (h:canonical a b c=tripleCanon e) : ∃ p:Perm, permute p e=(a,b,c) := by
  rcases e with ⟨x,y,z⟩
  obtain ⟨hab,hac,hbc⟩ := hc
  have ha := vertex_exhausts hs rfl (vertex_of_canon_left h)
  have hb := vertex_exhausts hs rfl (vertex_of_canon_mid h)
  have hc := vertex_exhausts hs rfl (vertex_of_canon_right h)
  obtain hx|hx|hx:=ha <;> obtain hy|hy|hy:=hb <;> obtain hz|hz|hz:=hc <;>
    subst a <;> subst b <;> subst c <;> try omega
  · exact ⟨.p012,rfl⟩
  · exact ⟨.p021,rfl⟩
  · exact ⟨.p102,rfl⟩
  · exact ⟨.p120,rfl⟩
  · exact ⟨.p201,rfl⟩
  · exact ⟨.p210,rfl⟩

def baseTags : Array Triple :=
  #[(6,9,7),(6,9,8),(6,10,7),(6,10,8),
    (9,7,4),(10,8,5),(7,4,0),(7,4,1),(10,5,2),(10,5,3),
    (4,0,1),(5,2,3),(0,1,0),(0,1,1),(2,3,2),(2,3,3)]

def kindFamily (k:Nat) : Nat :=
  if k<4 then 0 else if k<6 then 1 else if k<10 then 2 else if k<12 then 3 else 4

def kindPerm (p:Perm) : Nat→Nat := fun k=>6*k+p.id

theorem bit_lt (b:Bool) : bit b≤1 := by cases b <;> decide

theorem oldTag_of (G:Geometry) (h:HInfo) (hh:h∈G.hubs) (f:Bool) :
    G.tag (h.x f)=ot h.s f := by
  cases f
  · exact (G.hub_tag h hh).1
  · exact (G.hub_tag h hh).2

theorem hqTag (G:Geometry) (h:HInfo) (hh:h∈G.hubs) (f:Bool) :
    G.tag (h.p f).q=qt h.s := by
  have hP:=G.hub_port h hh f
  rw [←hP.2.1]
  exact (G.port_tag _ hP.1).2.2

theorem ifaceTag (G:Geometry) (h:HInfo) (hh:h∈G.hubs) (f:Bool) :
    G.tag (iface (h.p f))=(if h.s then zt h.s else wt h.s) := by
  have hP:=G.hub_port h hh f
  have hpg := G.port_tag _ hP.1
  unfold iface
  rw [←hP.2.1]
  cases hs : (h.p f).s
  · simpa [hs] using hpg.2.1
  · simpa [hs] using hpg.1

theorem template_tags {G:Geometry} {k:Nat} {e:Triple} (h:Temp G k e) :
    k<16 ∧ tagTriple G.tag e=baseTags[k]! := by
  cases h with
  | backbone s t hc hz hw =>
    have ha:=G.apex_tag
    cases s <;> cases t <;> simp [bit,zt,wt] at hz hw <;>
      simp [tagTriple,bit,baseTags,ha,hz,hw]
  | port p hp =>
    obtain ⟨hz,hw,hq⟩ := G.port_tag p hp
    cases hsp : p.s <;> simp [hsp,zt,wt,qt,bit] at hz hw hq <;>
      simp [tagTriple,hsp,bit,baseTags,hz,hw,hq]
  | entrance h f hh =>
    have hp := ifaceTag G h hh f
    have hq := hqTag G h hh f
    have hx := oldTag_of G h hh f
    cases hs : h.s <;> cases f <;> simp [hs,bit,qt,ot,zt,wt] at hp hq hx <;>
      simp [tagTriple,hs,bit,baseTags,hp,hq,hx]
  | center h hh =>
    have hq := hqTag G h hh false
    have ⟨ha,hb⟩:=G.hub_tag h hh
    cases hs:h.s <;> simp [hs,bit,qt,ot,HInfo.p] at hq ha hb <;>
      simp [tagTriple,hs,bit,baseTags,hq,ha,hb]
  | leaf h k f hh hk hs hl =>
    have ⟨ha,hb⟩:=G.hub_tag h hh
    have hx:=oldTag_of G k hk f
    rw [←hs] at hx
    cases hs':h.s <;> cases f <;> simp [hs',bit,ot] at ha hb hx <;>
      simp [tagTriple,hs',bit,baseTags,ha,hb,hx]

end Hypertree.Portal

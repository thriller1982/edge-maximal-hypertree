module

public import GenPortHubs

@[expose] public section

namespace Hypertree.Portal.APSupply

theorem deck_full_cross {X:APSet} {r:Nat} (B:r≤deckWidth X*deckSize X) :
    FullCross (deckGeometry X r B) := by
  intro p hp q hq h
  obtain ⟨s,a,d,ha,ha',hd,rfl⟩:=mem_deck.mp hp
  obtain ⟨t,b,e,hb,hb',he,rfl⟩:=mem_deck.mp hq
  have ha'' := digit_lt hd
  have hb'' := digit_lt he
  exact Or.inl ⟨s,t,a-d,b+e,h,by omega,by omega,rfl,rfl⟩

theorem deck_includes_own {X:APSet} {r:Nat} (B:r≤deckWidth X*deckSize X) :
    IncludesOwn (deckGeometry X r B) := fun p hp=>Or.inr ⟨p,hp,rfl,rfl⟩


end Hypertree.Portal.APSupply

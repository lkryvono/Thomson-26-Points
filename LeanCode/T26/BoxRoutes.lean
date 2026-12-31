module
public import T26.BoxJoin
public import T26.Registry8

@[expose] public section
noncomputable section
namespace T26.Assembly.Production
open T26.NetPaid

def InBook (c : Nat) (t : ProofTree) : Entry := (c,t.lib)

theorem registryProof {c : Nat} {t : ProofTree} (g : T26.Assembly.Production.Covers c t) :
    Routed c t.lib :=
  ⟨t.e,t.root,t.inv,t.branches,g.1,g.2⟩

def bookList (codes : List Nat) (trees : Nat → ProofTree) :=
  codes.map fun c => InBook c (trees c)

def PaidList (book : List Entry) : Prop := ∀ p ∈ book, ∀ z ∈ p.2, Pay8 z

theorem joinLists {a b : List Entry} (h : PaidList a) (k : PaidList b) :
    PaidList (a ++ b) := by
  intro p hp
  exact (List.mem_append.mp hp).elim (h p) (k p)

theorem payOne {c : Nat} {t : ProofTree} (h : ∀ z ∈ t.lib, Pay8 z) :
    PaidList [InBook c t] := by
  intro p hp
  rw [List.mem_singleton.mp hp]
  exact h

theorem routeList {codes : List Nat} {trees : Nat → ProofTree}
    (h : ∀ c ∈ codes, T26.Assembly.Production.Covers c (trees c)) :
    T26.NetPaid.Covers (bookList codes trees) := by
  rintro p hp
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hp
  exact registryProof (h c hc)

theorem payList {codes : List Nat} {trees : Nat → ProofTree}
    (h : ∀ c ∈ codes, ∀ z ∈ (trees c).lib, Pay8 z) : PaidList (bookList codes trees) := by
  rintro p hp
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hp
  exact h c hc

theorem bookKeys (codes : List Nat) (trees : Nat → ProofTree) :
    (bookList codes trees).map Prod.fst = codes := by
  simp [bookList,InBook,Function.comp_def]

end T26.Assembly.Production
end

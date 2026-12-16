import Separator.Odd

/-!
# Long augmentation separator

Here X is the separator. R is the union of the odd pieces, and Z gives
one representative per connected component of R. The rest of the graph
is the remainder. Component sizes need no rounding: u/2 is a lower
bound on the size parameter in the written proof.
-/
namespace Separator
open CliqueCompletion
noncomputable section
open Classical
variable {V : Type}

structure Partition (G : Graph V) (a u : Nat) (X R Z : V → Prop) : Prop where
  separate : ∀ i, R i → ¬X i
  boundary : ∀ i j, R i → G.edge i j → R j ∨ X j
  labels : ∀ i, Z i → R i
  cover : ∀ i, R i → ∃ z, Z z ∧ Walk G R i z
  unique : ∀ i j, Z i → Z j → Walk G R i j → i = j
  odd : ∀ i, R i → OddNat (size G (comp G R i))
  critical : ∀ i, R i → ∀ j, comp G R i j → Feasible G (fun v => comp G R i v ∧ v≠j)
  order : u ≤ G.vs.length
  volume : u ≤ size G (fun i => R i ∨ X i)
  balance : ∀ i, R i → u ≤ 2 * size G (fun j => ¬ comp G R i j)
  nontrivial : a ≤ 3*u
  lower : size G Z ≤ size G X
  upper : a * (size G X + 2) ≤ a * size G Z + 6*u

theorem refineSplit {G : Graph V} {a u : Nat} {Y D : V → Prop}
    (h : Split G a u Y D) (has : ∃ f, Legal G f ∧ Full f) :
    ∃ X R Z, Partition G a u X R Z := by
  obtain ⟨p,pm⟩ := bestExists G D
  obtain ⟨R,q,sub,qm,all,amount⟩ := findLoose G D pm
  let X := fun i => Y i ∨ D i ∧ ¬R i
  let Z := fun i => R i ∧ q i=i
  have count : size G Z = holes G q R := (residentCount qm.1).symm
  have dis := h.separate
  have boundary (i j : V) (ri : R i) (e : G.edge i j) : R j ∨ X j := by
    have := h.boundary i j (sub i ri) e
    unfold X
    grind
  refine ⟨X,R,Z,?_,boundary,fun _ hi => hi.1,?_,?_,?_,?_,h.order,?_,?_,
    h.nontrivial,?_,?_⟩
  · unfold X; grind
  · intro i ri
    obtain ⟨z,path,fixed⟩ := meetHole all qm ri
    exact ⟨z,⟨(walkEnds path).2,fixed⟩,path⟩
  · intro i j hi hj conn
    exact uniqueInComponent all conn q qm hi.2 hj.2
  · exact fun i ri => (oddComponent all ri).1
  · exact fun i ri => (oddComponent all ri).2
  · apply Nat.le_trans h.reach
    apply subSize
    unfold X
    grind
  · intro i _
    exact h.balance (comp G R i) (fun j hj => sub j (walkEnds hj).2) (connComp G R i)
  · obtain ⟨f,hf,pf⟩ := has
    rw [count]
    exact Nat.le_trans (qm.2 _ hf) (matchedBoundary boundary hf pf)
  · have totalX : size G X = size G Y + size G (fun i => D i ∧ ¬R i) :=
      addSize (fun _ => Iff.rfl) (by grind)
    have totalD : size G D = size G R + size G (fun i => D i ∧ ¬R i) :=
      addSize (by grind) (by grind)
    have eq : size G X + holes G p D ≤ size G Y + size G Z := by omega
    have endp := h.cost p pm.1.1
    have mult := Nat.mul_le_mul_left a eq
    simp only [Nat.mul_add] at endp mult ⊢
    omega

/-- A finite graph admitting a perfect matching. If every perfect matching
uses more than 4*(L+1)*(256*a*L*L+1) non-base edges, where the base
matching misses precisely r and s, then it has the stated partition. -/
theorem longSeparator [DecidableEq V] {G : Graph V} {b : V → V}
    {r s : V} {a L : Nat}
    (hb : Legal G b) (bb : Pair b r s) (abig : 4 ≤ a) (lpos : 1 ≤ L)
    (level : G.vs.length ≤ 2^L)
    (existsM : ∃ f, Legal G f ∧ Full f)
    (far : ∀ f, Legal G f → Full f → 2 * threshold a L < cost G b f) :
    ∃ u X R Z, Partition G a u X R Z := by
  obtain ⟨u,Y,D,cut⟩ := longAugmentation hb bb abig lpos level existsM far
  exact ⟨u, refineSplit cut existsM⟩

end
end Separator

#print axioms Separator.longSeparator

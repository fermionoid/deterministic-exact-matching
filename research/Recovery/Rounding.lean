import Recovery.Peel

/-! The cost inequality for Edmonds' perfect matching polytope over
integer numerators. This proof uses only finite counting and induction. -/
namespace Recovery
open CliqueCompletion Separator
noncomputable section
open Classical
variable {V : Type} {G : Graph V} {D A B S T : V → Prop}
  {x y c : V → V → Nat} {p : V → V} {k r : Nat}

theorem totalStrict {f g : V → Nat} (G : Graph V) (le : ∀ i, f i ≤ g i)
    {i : V} (lt : f i < g i) : total G.vs f < total G.vs g := by
  have u : total G.vs (fun j=>f j+one (j=i)) ≤ total G.vs g := by
    apply lessTotal
    intro j _
    by_cases e : j=i
    · subst j; simp; omega
    · simp [e,le j]
  rw [addTotal] at u
  have eq : total G.vs (fun j=>one (j=i))=1 := singleton G i
  rw [eq] at u
  omega

def width (G : Graph V) (x : V → V → Nat) :=
  total G.vs (fun i=>size G (fun j=>0 < x i j))

theorem narrower {s t : Nat} {w : V → V → Nat} (G : Graph V)
    (d : Difference s t x y w) (drops : Drops x y) : width G y < width G x := by
  obtain ⟨i,j,gone,e⟩ := drops
  apply totalStrict G (i:=i)
  · intro v
    exact subSize (fun _ a=>d.smaller a)
  · exact shrinkSize (fun _ a=>d.smaller a) gone (by omega)

theorem nonempty (h : 1 < size G A) : ∃ i, A i := by
  apply Classical.byContradiction
  intro no
  have e : A = (fun _=>False) :=
    funext (fun i=>propext (iff_of_false (fun hi=>no ⟨i,hi⟩) id))
  simp [e,size,mass] at h

theorem restore (fr : Frame G D r x) {s t : Nat} (sp : 0 < s)
    (eq : s*r=k+t) (hp : Covers D x p)
    (diff : Difference s t x y (mark D p)) (ih : Lower G D k y) :
    Lower G D r x := by
  intro c z aim
  have h := ih c z (fun q hq=>aim q ⟨hq.1,fun i di=>diff.smaller (hq.2 i di)⟩)
  have g := Nat.mul_le_mul_left t (aim p hp)
  have u := diff.cost G D c
  rw [markCost G (fr.stable hp)] at u
  apply Nat.le_of_mul_le_mul_left (c:=s) _ sp
  rw [←Nat.mul_assoc,eq,Nat.add_mul]
  omega

/-- Integer-scaled weighted rounding. The variable k in Lower can be any
common lower bound on the costs of supported perfect matchings. -/
theorem weighted {D : V → Prop} {r : Nat} {x : V → V → Nat} (fr : Fractional G D r x) : Lower G D r x := by
  by_cases zero : r=0
  · intro c k _; rw [zero,Nat.zero_mul]; exact Nat.zero_le _
  obtain ⟨s,t,k,p,y,sp,eq,hp,diff,next,exit⟩ := peel fr (by omega)
  apply restore fr.toFrame sp eq hp diff
  rcases exit with trivial|drop|tight
  · intro c z _; rw [trivial,Nat.zero_mul]; exact Nat.zero_le _
  · have smaller := narrower G diff drop
    exact weighted next
  by_cases stop : k=0
  · intro c z _; rw [stop,Nat.zero_mul]; exact Nat.zero_le _
  obtain ⟨A,sub,odd,large,other,value⟩ := tight
  let B := rest D A
  have parts : Divide D A B := divideRest sub
  obtain ⟨i,ai⟩ := nonempty large
  obtain ⟨j,bj⟩ := nonempty other
  have oddB := evenOther parts (next.even (by omega)) odd
  have valueB := (parts.equal next.toFrame).symm.trans value
  have na := parts.rev.sep j bj
  have nb := parts.sep i ai
  have smallL : size G (augmentSet A j) < size G D := by
    rw [parts.count G,augmentSize G na]
    exact Nat.add_lt_add_left other _
  have smallR : size G (augmentSet B i) < size G D := by
    rw [parts.rev.count G,augmentSize G nb]
    exact Nat.add_lt_add_left large _
  apply tightBound next.toFrame parts ai bj value
  · exact weighted (contractOdd next parts na odd value)
  · exact weighted (contractOdd next parts.rev nb oddB valueB)
termination_by (size G D,width G x)
decreasing_by all_goals decreasing_tactic

end
end Recovery

#print axioms Recovery.weighted

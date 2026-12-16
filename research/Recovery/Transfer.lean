import Recovery.Induced

/-! Apply a separator in the current graph or after two vertex deletions. -/
namespace Recovery
open CliqueCompletion Separator
noncomputable section
open Classical
variable {V : Type} {G : Graph V} {D H : V → Prop} {b : V → V}

def group (R : Subtype H → Prop) (z i : V) : Prop :=
  ∃ hz : H z, up (comp (induce G H) R ⟨z,hz⟩) i

theorem groupEq {R : Subtype H → Prop} (z : Subtype H) :
    group (G:=G) R z.val = up (comp (induce G H) R z) := by
  funext i
  apply propext
  exact ⟨fun ⟨_,a⟩ => a,fun g => ⟨z.property,g⟩⟩

theorem wallFromDeletion {a u : Nat} {X R Z : Subtype H → Prop}
    (P : Partition (induce G H) a u X R Z)
    (sub : ∀ i, H i → D i)
    (loss : size G (rest D H) ≤ 2) :
    Wall G D a u (fun i => up X i ∨ rest D H i) (up Z) (group (G:=G) R) := by
  let C := group (G:=G) R
  let X' := fun i => up X i ∨ rest D H i
  have hit (i : V) (z : up Z i) : up R i := by
    obtain ⟨h,zi⟩ := z
    exact ⟨h,P.labels _ zi⟩
  have use {i j : V} (x : C i j) : up R j := by
    obtain ⟨hi,hj,walk⟩ := x
    exact ⟨hj,(walkEnds walk).2⟩
  have guard (i : V) (h : up R i) : ¬X' i := by
    obtain ⟨a,z⟩ := h
    rintro (⟨b,f⟩|f)
    · exact P.separate _ z f
    · exact f.2 a
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,P.nontrivial,?_⟩
  · rintro i (x|x)
    · exact sub i (upSub X x)
    · exact x.1
  · intro z i _ hi
    exact ⟨sub _ (upSub R (use hi)),guard i (use hi)⟩
  · rintro z w i ⟨hz,zz⟩ ⟨hw,zw⟩ ⟨_,h1,b1⟩ ⟨_,h2,b2⟩
    exact congrArg Subtype.val (P.unique ⟨z,hz⟩ ⟨w,hw⟩ zz zw
      (concatenate b1 (reverseWalk b2)))
  · rintro z ⟨hz,zz⟩
    have he : C z = up (comp (induce G H) R ⟨z,hz⟩) := groupEq ⟨z,hz⟩
    change OddNat (size G (C z))
    rw [he,←upSize]
    exact P.odd _ (P.labels _ zz)
  · rintro z i j ⟨hz,zz⟩ ⟨_,hi,ci⟩ dj edge
    by_cases hj : H j
    · rcases P.boundary ⟨i,hi⟩ ⟨j,hj⟩ (walkEnds ci).2 edge with rj|xj
      · exact .inl ⟨hz,hj,Walk.step ci edge rj⟩
      · exact .inr (.inl ⟨hj,xj⟩)
    · exact .inr (.inr ⟨dj,hj⟩)
  · have := P.order
    rw [sizeInduced] at this
    exact Nat.le_trans this (subSize sub)
  · have vol := P.volume
    rw [upSize] at vol
    apply Nat.le_trans vol
    apply subSize
    rintro i ⟨hi,ri|xi⟩
    · obtain ⟨z,zz,reach⟩ := P.cover ⟨i,hi⟩ ri
      exact .inr ⟨z.val,⟨z.property,zz⟩,z.property,hi,reverseWalk reach⟩
    · exact .inl (.inl ⟨hi,xi⟩)
  · rintro z ⟨hz,zz⟩
    have bal := P.balance ⟨z,hz⟩ (P.labels _ zz)
    rw [upSize] at bal
    apply Nat.le_trans bal
    apply Nat.mul_le_mul_left
    apply subSize
    rintro i ⟨hi,none⟩
    exact ⟨sub _ hi,fun ⟨_,_,path⟩=> none path⟩
  · have ub := P.upper
    rw [upSize,upSize] at ub
    have upp : size G X' ≤ size G (up X)+2 :=
      Nat.le_trans (unionBound (fun i h=>h)) (Nat.add_le_add_left loss _)
    exact Nat.le_trans (Nat.mul_le_mul_left a upp) ub

theorem splitOrRepair {a L : Nat}
    (hb : PM G b) (sd : Stable D b)
    (abig : 4*(L+1) ≤ a) (level : G.vs.length ≤ 2^L)
    (sub : ∀ i, H i → D i) (loss : size G (rest D H) ≤ 2)
    (feas : ∃ f, PM (induce G H) f) :
    CanSplit G D a b ∨ Quick (induce G H) (radius a L) := by
  by_cases cut : CanSplit G D a b
  · exact .inl cut
  right
  intro base hbase x y xy
  apply Classical.byContradiction
  intro none
  have n : (induce G H).vs.length ≤ 2^L := by
    rw [sizeInduced]
    exact Nat.le_trans (boundSize _ _) level
  obtain ⟨g,u,_,_,_,gl,small,h⟩ := adaptiveSeparator hbase xy abig n
     (by obtain ⟨f,hf⟩ := feas; exact ⟨f,hf⟩)
     (fun f hf full => Nat.lt_of_not_ge fun le => none ⟨f,hf,full,le⟩)
  have loc := localScale a L g abig gl
  rw [sizeInduced] at small
  exact cut (pinning (wallFromDeletion h sub loss) (by omega) loc.2.2
    (Nat.le_trans small (subSize sub)) hb sd)

end
end Recovery

#print axioms Recovery.splitOrRepair

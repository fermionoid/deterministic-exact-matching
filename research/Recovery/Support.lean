import Recovery.Fractional

/-! A positive regular fractional solution obeying the odd cuts has a
perfect matching in its support. We use the elementary barrier proof. -/
namespace Recovery
open CliqueCompletion Separator
noncomputable section
open Classical
variable {V : Type} {G : Graph V} {D A B S T : V → Prop}
  {x y c : V → V → Nat} {p : V → V} {k r : Nat}

def supportGraph (G : Graph V) (x : V → V → Nat) : Graph V where
  vs := G.vs
  unique := G.unique
  full := G.full
  edge i j := 0 < x i j ∧ 0 < x j i
  sym := fun h => h.symm

theorem Fractional.massBound (fr : Fractional G D r x) (sr : Inside S D)
    {C : V → Prop} (sc : Inside C S) (odd : OddNat (size G C))
    (bd : ∀ i j, C i → S j → 0 < x i j → C j) :
    r ≤ selected G C (fun i=>selected G (rest D S) (x i)) := by
  have h := fr.odd C (fun i c=>sr i (sc i c)) odd
  rw [fr.cutValue] at h
  refine Nat.le_trans h (Nat.le_of_eq (selectedEq G ?_))
  intro i ci
  apply changeTotal
  intro j _
  by_cases u : 0 < x i j
  · have eq : rest D C j ↔ rest D S j := and_congr_right (fun _ =>
      not_congr ⟨sc j,fun sj=>bd i j ci sj u⟩)
    rw [eq]
  · simp [Nat.eq_zero_of_not_pos u]

theorem Fractional.support (fr : Fractional G D r x) (pos : 0 < r) :
    ∃ p, Covers D x p := by
  let H := supportGraph G x
  obtain ⟨p,pm⟩ := bestExists H D
  obtain ⟨U,q,sub,qm,all,amount⟩ := findLoose H D pm
  let Z := fun i => U i ∧ q i=i
  let C := comp H U
  have dis : apart Z C := by
    intro z w i zz zw ci cj
    exact uniqueInComponent all (concatenate ci (reverseWalk cj)) q qm zz.2 zw.2
  have every (z : V) (zz : Z z) :
      r ≤ selected G (C z) (fun i=>selected G (rest D U) (x i)) := by
    refine fr.massBound sub (fun _ h=>(walkEnds h).2) (oddComponent all zz.1).1 ?_
    intro i j ci uj e
    exact Walk.step ci ⟨e,by rwa [fr.sym]⟩ uj
  have h := selectedLe G (Z:=Z) (f:=fun _=>r) (g:=fun z=>
      selected G (C z) (fun i=>selected G (rest D U) (x i))) every
  rw [selectedConst,selParts G dis] at h
  have ub : selected G (unionOf Z C) (fun i=>selected G (rest D U) (x i)) ≤
      selected G D (fun i=>selected G (rest D U) (x i)) := by
    apply selectedMono
    · rintro i ⟨_,_,w⟩
      exact sub i (walkEnds w).2
    · exact fun i _=> Nat.le_refl _
  rw [fr.reverse D (rest D U)] at ub
  have reg : selected G (rest D U) (fun i=>selected G D (x i)) =
      selected G (rest D U) (fun _=>r) := selectedEq G (fun i hi=>fr.reg i hi.1)
  rw [reg,selectedConst] at ub
  have ct := Nat.le_of_mul_le_mul_right (Nat.le_trans h ub) pos
  have eq : holes H q U = size G Z := residentCount qm.1
  have sizeD : size H D = size G D := rfl
  have sizeU : size H U = size G U := rfl
  have cnt := (divideRest sub).count G
  have zero : holes H p D = 0 := by omega
  refine ⟨p,pm.1.1.1,?_⟩
  intro i di
  have ne : p i ≠ i := by
    intro v
    rw [residentCount pm.1] at zero
    have := posSize H (A:=fun j=>D j ∧ p j=j) (i:=i) ⟨di,v⟩
    omega
  exact ((pm.1.1.2 i).resolve_left ne).1

end
end Recovery

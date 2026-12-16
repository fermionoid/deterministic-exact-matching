import Recovery.Transfer

/-! Recover the first vertex or prove closeness to a signed optimum if the
active graph cannot be divided at the prescribed cost. -/
namespace Recovery
open CliqueCompletion Separator
noncomputable section
open Classical
variable {V : Type} {G : Graph V} {D H S : V → Prop} {b f : V → V}
  {o : Order V} {c s : Color V} {p q j a L : Nat}

def Outside (b f : V → V) (D : V → Prop) := ∀ i, ¬D i → f i=b i

theorem preserves {g : V → V} (hg : PM G g)
    (sd : Stable D b) (outside : Outside b g D) : Stable D g := by
  have h (i : V) (ni : ¬D i) : ¬D (g i) := by rw [outside i ni,sd i]; exact ni
  intro i
  exact ⟨fun d => Classical.byContradiction (fun ni => h i ni d),
         fun d => Classical.byContradiction (fun ni => h (g i) ni
          (by rwa [hg.1.1 i]))⟩

theorem costIsDiff [DecidableEq V] (G : Graph V) (b : V → V)
    {f : V → V} (full : Full f) : cost G b f = size G (diff b f) := by
  apply changeTotal
  intro i _
  by_cases h : f i=b i <;> simp [charge,diff,h,full i]

theorem fillBound (G : Graph V) (b f : V → V)
    (outside : Outside b f D) (z : Subtype H → Subtype H) (full : Full z) :
    size G (diff b (lift f z)) ≤
      size (induce G H) (diff (down (part b H) (partStable b H)) z) + size G (rest D H) := by
  rw [upSize]
  apply unionBound
  intro i h
  by_cases hi : H i
  · refine .inl ⟨hi,?_⟩
    unfold diff at *
    rw [onDomain f z hi] at h
    intro eq
    have cv := congrArg Subtype.val eq
    change (z ⟨i,hi⟩).val = part b H i at cv
    by_cases e : H (b i)
    · apply h
      simpa [part,hi,e] using cv
    · apply full ⟨i,hi⟩
      apply Subtype.ext
      simpa [part,hi,e] using cv
  · unfold diff at h
    rw [offDomain f z hi] at h
    exact .inr ⟨Classical.byContradiction (fun nd=>h (outside i nd)),hi⟩

theorem prefixChoice (hb : PM G b) (sd : Stable D b) (no : ¬CanSplit G D a b)
    (abig : 4 ≤ a) (lpos : 1 ≤ L) (level : G.vs.length ≤ 2^L)
    (unused : ∀ i, S i → ¬D i)
    (safe : PrefixSafe G o b (threshold a L+1) j S)
    {x : V} (dx : D x) (earlyRow : o.row x < j) (least : ∀ i, D i → o.row x ≤ o.row i)
    (hf : PM G f) (outside : Outside b f D) :
    o.priority x (b x) ≤ o.priority x (f x) := by
  apply Nat.le_of_not_gt
  intro better
  let y := f x
  let R := fun i => D i ∧ i ≠ x ∧ i ≠ y
  have xy : x≠y := Ne.symm (hf.2 x)
  have diffxy : y ≠ b x := by unfold y; grind
  have sub (i : V) (ri : R i) := ri.1
  have loss : size G (rest D R) ≤ 2 := by
    rw [←countTwo (G:=G) xy]
    apply subSize
    unfold rest R
    grind
  have stf := preserves hf sd outside
  have finv := hf.1.1
  have binv := hb.1.1
  unfold CliqueCompletion.Inv at binv finv
  have dy : D y := (stf x).mpr dx
  have sr : Stable R f := by
    intro i
    have := stf i
    unfold R y
    grind
  have bx := hb.2 x
  have by' := hb.2 y
  have rx : R (b x) := ⟨(sd x).mpr dx,bx,Ne.symm diffxy⟩
  have ry : R (b y) := ⟨(sd y).mpr dy,by grind,by'⟩
  let ref := down (part b R) (partStable b R)
  have pair : Pair ref ⟨b x,rx⟩ ⟨b y,ry⟩ := by
    refine ⟨fun eq => ?_,?_⟩
    · have h : b x = b y := congrArg Subtype.val eq
      grind
    · rintro ⟨i,ri⟩
      have h := (sd i).mpr ri.1
      simp only [ref,down,Subtype.ext_iff]
      unfold part R
      have := hb.2 i
      unfold R at ri
      grind
  have quick := (splitOrRepair hb sd abig lpos level sub loss ⟨_,downPM hf sr⟩).resolve_left no
  obtain ⟨z,hz,pz,lim⟩ := quick ref (downLegal (partLegal hb.1 R) (partStable b R)) _ _ pair
  rw [costIsDiff _ ref pz] at lim
  have fin := liftPM hf sr (p:=z) ⟨hz,pz⟩
  have count := fillBound G b f outside z pz
  change size G (diff b (lift f z)) ≤ size (induce G R) (diff ref z) + _ at count
  have short : Short G b (lift f z) (threshold a L+1) := by unfold Short; omega
  have same (i : V) (nd : ¬D i) : lift f z i = b i :=
    (offDomain f z (fun dr => nd dr.1)).trans (outside i nd)
  apply safe _ fin short (fun i h=>same i (unused i h))
  refine ⟨x,earlyRow,?_,?_⟩
  · rw [offDomain f z (by simp [R])]
    exact better
  · intro i le
    exact same i (fun di => Nat.not_lt_of_ge (least i di) le)


def gainLimit (a L : Nat) := threshold a L + 4*a*(timeCap a L+1)

def NearOpt (G : Graph V) (D : V → Prop) (a L : Nat) (s : Color V) (b : V → V) :=
  ∀ f, PM G f → Outside b f D → a*score G s b ≤ a*score G s f + (L+1)*size G D

theorem suffixChoice (hb : PM G b) (sd : Stable D b) (no : ¬CanSplit G D a b)
    (abig : 4 ≤ a) (lpos : 1 ≤ L) (level : G.vs.length ≤ 2^L)
    (unused : ∀ i, S i → ¬D i)
    (goals : Objectives G o c b p (gainLimit a L) j s S)
    (late : ∀ i, D i → j ≤ o.row i) :
    NearOpt G D a L s b := by
  have keep : size G (rest D D) ≤ 2 := by simp [rest,size,mass]
  have fast := (splitOrRepair hb sd abig lpos level (fun _ h=>h)
      keep ⟨_,downPM hb sd⟩).resolve_left no
  have mini : LocalMin (induce G D) (restrictColor s D) (down b sd) (gainLimit a L) := by
    intro p legal full close
    have matchP := liftPM hb sd (p:=p) ⟨legal,full⟩
    have small : Short G b (lift b p) (gainLimit a L) := by
      unfold Short
      rw [shortIsLocal G sd p,←costIsDiff _ _ full]
      exact close
    have le := goals.optimum (lift b p) matchP small
       (fun i h => offDomain _ _ (unused i h))
       (fun i lt => offDomain _ _ (fun h => Nat.not_lt_of_ge (late i h) lt))
    have := localScore G s b sd p
    omega
  intro f hf outside
  have df := preserves hf sd outside
  let v := 4*(timeCap a L+1)
  have cmp := suffixGap (downPM hb sd).1 (downPM hb sd).2
    (downPM hf df).1 (downPM hf df).2 mini fast (k:=4*a*(timeCap a L+1))
    (by unfold gainLimit; omega)
  have eq : lift b (down f df) = f := by
    funext i
    by_cases di : D i
    · rw [onDomain _ _ di]; rfl
    · exact (offDomain _ _ di).trans (outside i di).symm
  have localEq := localScore G s b sd (down f df)
  rw [eq] at localEq
  rw [sizeInduced] at cmp
  apply Nat.le_of_mul_le_mul_left (c:=v) _ (by unfold v; omega)
  have big := Nat.mul_le_mul_left (4*a*(timeCap a L+1)) (Nat.le_of_eq localEq.symm)
  unfold v threshold at *
  grind

end
end Recovery

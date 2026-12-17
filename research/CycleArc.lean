import CycleLayer

/-!
The global arc rounding inequality, using a penalty (4*r+1)*mass
per physical arc. Diameter is measured in hops. The conclusion gives
integer vertex labels, a bound on the number of violated inequalities,
and coverage of every negative closed walk by those violations.
-/
namespace CycleCore
noncomputable section
open Classical
variable {A V : Type}

private theorem nnSquare (x : Int) : 0≤x*x := by
  by_cases h : 0≤x
  · exact Int.mul_nonneg h h
  · have := Int.mul_nonneg (show 0≤ -x by omega) (show 0≤ -x by omega)
    rwa [Int.neg_mul_neg] at this

theorem maxBound (es : List A) (w : A → Int) : ∃ z, ∀ e ∈ es, w e ≤ z := by
  induction es with
  | nil => exact ⟨0,by simp⟩
  | cons a t ih =>
    obtain ⟨x,hx⟩ := ih
    refine ⟨max (w a) x,?_⟩
    intro e mem
    rcases List.mem_cons.mp mem with h|h
    · subst e; omega
    · specialize hx e h; omega

theorem numKeepLE (es : List A) (P Q : A → Prop) :
    number (keep es P) Q ≤ number es Q := by
  unfold number
  rw [numFilter]
  apply totalMono
  intro e _
  split
  · exact Int.le_refl _
  · exact (bitRange _).1

namespace Net
variable (G : Net V A)

def subset (es : List A) : Net V {e // e∈es} where
  src := fun e => G.src e.val
  dst := fun e => G.dst e.val
  cost := fun e => G.cost e.val
  pen := fun e => G.pen e.val

theorem forget {es : List A} {u v : V} {xs : List {e // e∈es}}
    (p : (G.subset es).Walk u xs v) :
    G.Walk u (xs.map Subtype.val) v := by
  induction p with
  | nil => exact .nil _
  | cons e _ ih => exact .cons e.val ih

theorem liftWalk {es : List A} {u v : V} {xs : List A}
    (p : G.Walk u xs v) (mem : ∀ e ∈ xs, e ∈ es) :
    ∃ ys, (G.subset es).Walk u ys v ∧ ys.length=xs.length := by
  induction p with
  | nil => exact ⟨[],.nil _,rfl⟩
  | cons e _ ih =>
    obtain ⟨ys,hy,hlen⟩ := ih fun x hx => mem x (by simp [hx])
    let a : {e // e∈es} := ⟨e,mem e (by simp)⟩
    exact ⟨a::ys,.cons a hy,by simp [hlen]⟩

theorem endpts {vs : List V} {es : List A} (inc : G.Inside vs es)
    {u v : V} {xs : List {e // e∈es}} (p : (G.subset es).Walk u xs v) :
    u=v ∨ (u∈vs ∧ v∈vs) := by
  induction p with
  | nil => exact Or.inl rfl
  | cons e _ ih =>
    have a : (G.subset es).src e ∈ vs ∧ (G.subset es).dst e ∈ vs := inc e.val e.property
    exact Or.inr ⟨a.1,ih.elim (fun eq => eq ▸ a.2) (fun both => both.2)⟩

theorem subReturns {vs : List V} {es : List A} {d : Nat} (inc : G.Inside vs es)
    (small : ∀ u ∈ vs, ∀ v ∈ vs, G.Within es u v d) :
    (G.subset es).Returns d := by
  intro u v xs p
  rcases G.endpts inc p with eq|both
  · subst v; exact ⟨[],.nil _,by simp⟩
  obtain ⟨ys,a,b,c⟩ := small v both.2 u both.1
  obtain ⟨zs,hz,le⟩ := G.liftWalk a b
  exact ⟨zs,hz,by omega⟩

theorem subCover {K : Int} (cov : G.Cover K) (nn : ∀ e, 0 ≤ G.pen e) (es : List A) :
    (G.subset es).Cover K := by
  intro u xs walk _ low
  have bad : total G.cost (xs.map Subtype.val)<0 := by
    simpa [total,List.map_map,subset,Function.comp_def] using low
  have t := G.allCovered cov nn _ _ (G.forget walk) bad
  simpa [total,List.map_map,subset,Function.comp_def] using t

def excess (Q : Nat) (p : V → Int) (e : A) :=
  (Q:Int)*G.deleted p e-G.pen e

theorem excessSum (Q : Nat) (p : V → Int) (es : List A) :
    total (G.excess Q p) es = (Q:Int)*total (G.deleted p) es - total G.pen es := by
  induction es with
  | nil => simp
  | cons e t ih =>
    rw [push,ih,push,push,Int.mul_add]
    unfold excess
    omega

theorem shortLeaf (vs : List V) (es : List A) (d Q : Nat)
    (hd : 0<d) (hq : 0<Q) (inc : G.Inside vs es)
    (small : ∀ u ∈ vs, ∀ v ∈ vs, G.Within es u v d)
    (ce : ∀ e, G.cost e≤1) (nn : ∀ e, 0≤G.pen e)
    (pe : ∀ e ∈ es, G.pen e ≤ Q)
    (cov : G.Cover ((2*(d:Int)+1)*(Q:Int))) :
    ∃ p, total (G.excess Q p) es ≤ 0 := by
  obtain ⟨p,h,_⟩ := (G.subset es).roundComponent d Q hd hq
    (G.subReturns inc small) (fun e => ce e.val) (fun e => nn e.val)
    (fun e => pe e.val e.property) (G.subCover cov nn es) es.attach
  have a : total ((G.subset es).deleted p) es.attach = total (G.deleted p) es := by
    exact congrArg List.sum (List.attach_map_val (l:=es) (f:=G.deleted p))
  have b : total (G.subset es).pen es.attach = total G.pen es :=
    congrArg List.sum (List.attach_map_val (l:=es) (f:=G.pen))
  rw [a,b] at h
  exact ⟨p,by rw [excessSum]; omega⟩

def Both (P : V → Prop) (e : A) := P (G.src e) ∧ P (G.dst e)

theorem subInside {vs : List V} {es : List A} (P : V → Prop)
    (inc : G.Inside vs es) : G.Inside (keep vs P) (keep es (G.Both P)) := by
  intro e he
  obtain ⟨a,b⟩ := (inKeep _ _ _).mp he
  exact ⟨(inKeep _ _ _).mpr ⟨(inc e a).1,b.1⟩,(inKeep _ _ _).mpr ⟨(inc e a).2,b.2⟩⟩

theorem subSparse {mu : Int} {es : List A} (P : A → Prop) (m : G.Multiplicity es mu) :
    G.Multiplicity (keep es P) mu := by
  intro u v
  exact Int.le_trans (numKeepLE es P _) (m u v)


/-- Charge the cut in just one direction. Raise the labels on the other
side enough that all incoming arcs of P are automatically safe. -/
theorem combine (es : List A) (Q : Nat) (nn : ∀ e, 0≤G.pen e)
    (P : V → Prop) (p q : V → Int) :
    ∃ z, total (G.excess Q z) es ≤
      total (G.excess Q p) (keep es (G.Both P)) +
      total (G.excess Q q) (keep es (G.Both (fun x => ¬P x))) +
      (Q:Int)*number es (G.Across P) := by
  obtain ⟨K,hK⟩ := maxBound es fun e => p (G.dst e)-q (G.src e)-G.cost e
  let f := fun v => if P v then p v else q v + K
  refine ⟨f,?_⟩
  unfold number
  rw [numFilter,numFilter,← scale,← together,← together]
  apply totalMono
  intro e he
  specialize hK e he
  have pos := nn e
  by_cases s : P (G.src e) <;> by_cases t : P (G.dst e)
  · simp [Both,Across,s,t,bit,excess,deleted,f]
  · simp [Both,Across,s,t,bit,excess,deleted,f]
    split <;> omega
  · have st : p (G.dst e) ≤ q (G.src e)+K+G.cost e := by omega
    simp [Both,Across,s,t,bit,excess,deleted,f,st]
    omega
  · have iff : q (G.dst e)+K ≤ q (G.src e)+K+G.cost e ↔
        q (G.dst e) ≤ q (G.src e)+G.cost e := by omega
    simp [Both,Across,s,t,bit,excess,deleted,f,iff]

private theorem addCharge (B mu s u v Q d x y z : Int)
    (sqpos : 0≤B) (qpos : 0≤Q)
    (left : B*x ≤ 2*mu*Q*(u*u)) (right : B*y ≤ 2*mu*Q*(v*v))
    (merge : z ≤ x+y+Q*d)
    (boundary : B*d ≤ 2*mu*(s*s-u*u-v*v)) :
    B*z ≤ 2*mu*Q*(s*s) := by
  have b := Int.mul_le_mul_of_nonneg_left boundary qpos
  have m := Int.mul_le_mul_of_nonneg_left merge sqpos
  have repr : B*(x+y+Q*d) = B*x+B*y+Q*(B*d) := by grind
  have repr' : Q*(2*mu*(s*s-u*u-v*v)) =
      2*mu*Q*(s*s)-2*mu*Q*(u*u)-2*mu*Q*(v*v) := by grind
  rw [repr] at m
  rw [repr'] at b
  omega

theorem light (vs : List V) (es : List A) (r Q : Nat) (mu : Int)
    (hr : 0<r) (hq : 0<Q) (hm : 0≤mu)
    (inc : G.Inside vs es) (m : G.Multiplicity es mu)
    (ce : ∀ e, G.cost e ≤ 1) (nn : ∀ e, 0≤G.pen e)
    (pe : ∀ e ∈ es, G.pen e ≤ Q)
    (cov : G.Cover ((2*((r+r:Nat):Int)+1)*(Q:Int))) :
    ∃ z, (r:Int)*r*total (G.excess Q z) es ≤ 2*mu*Q*((vs.length:Int)*vs.length) := by
  have aux (n : Nat) : ∀ X : List V, ∀ E : List A, X.length=n →
      G.Inside X E → G.Multiplicity E mu → (∀ e ∈ E, G.pen e ≤ Q) →
      ∃ z, (r:Int)*r*total (G.excess Q z) E ≤ 2*mu*Q*((X.length:Int)*X.length) := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro X E size ends sparse cap
      rcases G.cutOrShort X E r mu hr hm sparse ends with ⟨P,h⟩ | short
      · let T := fun x => ¬P x
        have l := keepLength X P
        have j := keepLength X T
        have both : number X P + number X T = X.length := numComplement X P
        change 0 < number X P ∧ 0 < number X T ∧ _ at h
        obtain ⟨p,left⟩ := ih (keep X P).length (by omega)
          (keep X P) (keep E (G.Both P)) rfl (G.subInside P ends)
          (G.subSparse _ sparse) (fun e he => cap e ((inKeep _ _ _).mp he).1)
        obtain ⟨q,right⟩ := ih (keep X T).length (by omega)
          (keep X T) (keep E (G.Both T)) rfl (G.subInside T ends)
          (G.subSparse _ sparse) (fun e he => cap e ((inKeep _ _ _).mp he).1)
        obtain ⟨z,merge⟩ := G.combine E Q nn P p q
        rw [← l] at left
        rw [← j] at right
        exact ⟨z,addCharge _ _ _ _ _ _ _ _ _ _ (nnSquare _) (by omega)
          left right merge h.2.2⟩
      · obtain ⟨z,small⟩ := G.shortLeaf X E (r+r) Q (by omega) hq ends short ce nn cap cov
        have a := Int.mul_le_mul_of_nonneg_left small (nnSquare r)
        rw [Int.mul_zero] at a
        exact ⟨z,Int.le_trans a (Int.mul_nonneg
          (Int.mul_nonneg (Int.mul_nonneg (by decide) hm) (by omega)) (nnSquare _))⟩
  exact aux vs.length vs es rfl inc m pe


/-- The indices have nonnegative *unscaled* masses G.pen e / Q.
All assumptions use the input graph, with no auxiliary decomposition.
For each ordered pair, mu bounds its number of physical positions.
The output simultaneously meets every negative closed walk. -/
theorem arcRounding (vs : List V) (es : List A) (r Q : Nat) (mu : Int)
    (hr : 0 < r) (hq : 0 < Q) (hm : 0 ≤ mu)
    (inc : G.Inside vs es) (all : ∀ e, e ∈ es) (mult : G.Multiplicity es mu)
    (ce : ∀ e, G.cost e ≤ 1) (nn : ∀ e, 0 ≤ G.pen e) (cov : G.Cover Q) :
    ∃ lab : V → Int,
      (r:Int)*r*((Q:Int)*total (G.deleted lab) es) ≤
        (r:Int)*r*((4*(r:Int)+1)*total G.pen es) + 2*mu*Q*((vs.length:Int)*vs.length) ∧
      ∀ u xs, G.Walk u xs u → total G.cost xs < 0 →
        ∃ e ∈ xs, e ∈ es ∧ G.deleted lab e=1 := by
  let k := 4*(r:Int)+1
  let H := { G with pen := fun e => k*G.pen e }
  have kpos : 0 ≤ k := by unfold k; omega
  have nonneg (e : A) : 0 ≤ H.pen e := Int.mul_nonneg kpos (nn e)
  have covered : H.Cover ((2*((r+r:Nat):Int)+1)*(Q:Int)) := by
    intro u xs path _ bad
    have mapWalk {i j : V} {p : List A} (a : H.Walk i p j) : G.Walk i p j := by
      induction a with
      | nil => exact .nil _
      | cons e _ ih => exact .cons e ih
    have old := G.allCovered cov nn _ _ (mapWalk path) bad
    change _ ≤ total (fun e => k * G.pen e) xs
    rw [scale]
    rw [show 2*((r+r:Nat):Int)+1=k by unfold k; omega]
    exact Int.mul_le_mul_of_nonneg_left old kpos
  let P := fun e => H.pen e ≤ (Q:Int)
  obtain ⟨lab,paid⟩ := H.light vs (keep es P) r Q mu hr hq hm
    (fun e he => inc e ((inKeep _ _ _).mp he).1)
    (H.subSparse P mult) ce nonneg (fun e he => ((inKeep _ _ _).mp he).2) covered
  have mono : total (H.excess Q lab) es ≤ total (H.excess Q lab) (keep es P) := by
    rw [numFilter]
    apply totalMono
    intro e _
    split
    · exact Int.le_refl _
    · rename_i heavy
      unfold P at heavy
      unfold excess deleted
      split <;> omega
  have full := Int.le_trans (Int.mul_le_mul_of_nonneg_left mono (nnSquare r)) paid
  rw [excessSum,Int.mul_sub] at full
  have mass : total H.pen es = (4*(r:Int)+1)*total G.pen es := scale es k G.pen
  rw [mass] at full
  change (r:Int)*r*((Q:Int)*total (G.deleted lab) es) -
    (r:Int)*r*((4*(r:Int)+1)*total G.pen es) ≤ _ at full
  refine ⟨lab,by omega,?_⟩
  intro u xs path bad
  apply Classical.byContradiction
  intro miss
  have kept : ∀ e ∈ xs, G.Survives lab e := by
    intro e he
    unfold Survives
    apply Classical.byContradiction
    intro fail
    exact miss ⟨e,he,all e,by unfold deleted; rw [ite_eq_right fail]⟩
  have := G.safe lab path kept
  omega

end Net
end
end CycleCore

#print axioms CycleCore.Net.subReturns
#print axioms CycleCore.Net.subCover
#print axioms CycleCore.Net.shortLeaf
#print axioms CycleCore.Net.combine
#print axioms CycleCore.Net.light
#print axioms CycleCore.Net.arcRounding

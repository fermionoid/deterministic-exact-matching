import Init

/-!
An integer proof of the negative-cycle reweighting and rounding step.
The graph here is one strong component with a positive diameter bound. Edges
are indexed, so distinct parallel edges have separate coordinates.
The decomposition into such components is outside this file.
-/
namespace CycleCore

variable {A V : Type}

def total (w : A → Int) (xs : List A) : Int := (xs.map w).sum

@[simp] theorem empty (w : A → Int) : total w [] = 0 := rfl

@[simp] theorem push (w : A → Int) (a : A) (t : List A) :
    total w (a::t) = w a + total w t := by simp [total]

@[simp] theorem cat (w : A → Int) (x y : List A) :
    total w (x++y) = total w x + total w y := by
  simp [total,List.sum_append]

theorem positive (w : A → Int) (h : ∀ e, 0 ≤ w e) (xs : List A) :
    0 ≤ total w xs := by
  induction xs with
  | nil => simp
  | cons e t ih => rw [push]; exact Int.add_nonneg (h e) ih

theorem budget (w : A → Int) (c : Int) (h : ∀ e, w e ≤ c) (xs : List A) :
    total w xs ≤ xs.length * c := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    have := h a
    simp only [push,List.length_cons,Int.natCast_add,Int.natCast_one,
      Int.add_mul,Int.one_mul]
    omega

/-- Cut after the last maximum of the prefix costs, including the empty prefix. -/
theorem peak (w : A → Int) (xs : List A) :
    ∃ a b, xs=a++b ∧
      (∀ u v, xs=u++v → total w u ≤ total w a) ∧
      (∀ u v, b=u++v → u≠[] → total w u < 0) := by
  induction xs with
  | nil =>
    refine ⟨[],[],rfl,?_,?_⟩
    · intro u v eq
      cases u <;> simp_all
    · intro u v eq ne
      cases u <;> simp_all
  | cons x xs ih =>
    obtain ⟨a,b,eq,mx,tail⟩ := ih
    by_cases ha : 0 ≤ total w (x::a)
    · refine ⟨x::a,b,by rw [eq]; rfl,?_,tail⟩
      intro u v h
      cases u with
      | nil => exact ha
      | cons y u =>
        obtain ⟨rfl,rest⟩ := List.cons.inj h
        rw [push,push]
        exact Int.add_le_add_left (mx u v rest) _
    · have small : ∀ y u v, x::xs=(y::u)++v → total w (y::u) < 0 := by
        intro y u v h
        obtain ⟨rfl,rest⟩ := List.cons.inj h
        have := mx u v rest
        rw [push] at ha ⊢
        omega
      refine ⟨[],x::xs,rfl,?_,?_⟩
      · intro u v h
        cases u with
        | nil => exact Int.le_refl _
        | cons y u => exact Int.le_of_lt (small y u v h)
      · intro u v h ne
        cases u with
        | nil => contradiction
        | cons y u => exact small y u v h

theorem rotateNegative (w : A → Int) (xs : List A) (neg : total w xs < 0) :
    ∃ a b, xs=a++b ∧ ∀ u v, b++a=u++v → u≠[] → total w u < 0 := by
  obtain ⟨a,b,eq,mx,tail⟩ := peak w xs
  refine ⟨a,b,eq,?_⟩
  intro u v h ne
  rcases List.append_eq_append_iff.mp h with ⟨t,hu,ha⟩ | ⟨t,hb,_⟩
  · have ht := mx t (v++b) (by rw [eq,ha,List.append_assoc])
    rw [eq,cat] at neg
    rw [hu,cat]
    omega
  · exact tail u t hb ne

/-- A prefix crosses the threshold, and overshoots by less than one cap. -/
theorem firstCrossing (m : A → Int) (cap : Int) (hm : ∀ e, m e ≤ cap)
    (xs : List A) (s : Int) (pos : 0 < s) (big : s ≤ total m xs) :
    ∃ u v, xs=u++v ∧ u≠[] ∧ s ≤ total m u ∧ total m u < s+cap := by
  induction xs generalizing s with
  | nil => simp only [empty] at big; omega
  | cons e t ih =>
    by_cases he : s ≤ m e
    · have := hm e
      exact ⟨[e],t,rfl,by simp,by simp; omega,by simp; omega⟩
    · rw [push] at big
      obtain ⟨u,v,h,_,lo,hi⟩ := ih (s-m e) (by omega) (by omega)
      exact ⟨e::u,v,by rw [h]; rfl,by simp,by rw [push]; omega,by rw [push]; omega⟩

structure Net (V A : Type) where
  src : A → V
  dst : A → V
  cost : A → Int
  pen : A → Int

namespace Net
variable (G : Net V A)

inductive Walk : V → List A → V → Prop where
  | nil (u : V) : Walk u [] u
  | cons (e : A) {p : List A} {v : V} :
      Walk (G.dst e) p v → Walk (G.src e) (e::p) v

theorem join {u v z : V} {a b : List A} (h : G.Walk u a v) (k : G.Walk v b z) :
    G.Walk u (a++b) z := by
  induction h with
  | nil => exact k
  | cons e _ ih => exact .cons e (ih k)

theorem splitWalk {u z : V} {a b : List A} (h : G.Walk u (a++b) z) :
    ∃ v, G.Walk u a v ∧ G.Walk v b z := by
  induction a generalizing u with
  | nil => exact ⟨u,.nil _,h⟩
  | cons e t ih =>
    cases h with
    | cons _ next =>
      obtain ⟨v,st,ed⟩ := ih next
      exact ⟨v,.cons e st,ed⟩

/-- A circuit has no nonempty proper closed subwalk in the indicated order. -/
def Simple (xs : List A) : Prop :=
  xs ≠ [] ∧ ¬∃ u v a b c, xs=a++b++c ∧
    G.Walk u a v ∧ G.Walk v b v ∧ G.Walk v c u ∧ b≠[] ∧ a++c≠[]

def Cover (limit : Int) := ∀ u xs, G.Walk u xs u → G.Simple xs →
  total G.cost xs < 0 → limit ≤ total G.pen xs

def Returns (d : Nat) := ∀ u v xs, G.Walk u xs v → ∃ ys, G.Walk v ys u ∧ ys.length ≤ d

def adjusted (Q : Int) (e : A) := Q * G.cost e + G.pen e

theorem sumAdjusted (Q : Int) (xs : List A) :
    total (G.adjusted Q) xs = Q * total G.cost xs + total G.pen xs := by
  induction xs with
  | nil => simp
  | cons e t ih =>
    rw [push,ih,push,push]
    unfold adjusted
    rw [Int.mul_add]
    omega


theorem allCovered {limit : Int} (cov : G.Cover limit)
    (nonneg : ∀ e, 0 ≤ G.pen e) (u : V) (xs : List A)
    (path : G.Walk u xs u) (neg : total G.cost xs < 0) :
    limit ≤ total G.pen xs := by
  have aux (l : Nat) : ∀ v ys, ys.length ≤ l → G.Walk v ys v →
      total G.cost ys < 0 → limit ≤ total G.pen ys := by
    induction l with
    | zero =>
      intro v ys le _ bad
      have : ys=[] := List.length_eq_zero_iff.mp (by omega)
      simp [this] at bad
    | succ l ih =>
      intro z ys le h bad
      by_cases hs : G.Simple ys
      · exact cov z ys h hs bad
      have nz : ys ≠ [] := by intro hz; simp [hz] at bad
      have ex := Classical.byContradiction (fun hn => hs ⟨nz,hn⟩)
      obtain ⟨i,j,a,b,c,rfl,aa,bb,cc,nb,nac⟩ := ex
      have bp : 0 < b.length := List.length_pos_iff.mpr nb
      have ap : 0 < (a++c).length := List.length_pos_iff.mpr nac
      simp only [List.length_append] at le ap
      have a0 := positive _ nonneg a
      have b0 := positive _ nonneg b
      have c0 := positive _ nonneg c
      simp only [cat] at bad ⊢
      by_cases e : total G.cost b < 0
      · have := ih j b (by omega) bb e
        omega
      · have := ih i (a++c) (by rw [List.length_append]; omega)
          (G.join aa cc) (by rw [cat]; omega)
        rw [cat] at this
        omega
  exact aux xs.length u xs (by omega) path neg

theorem boundedReturn (d : Nat) (Q : Int) (pos : 0<Q)
    (ce : ∀ e, G.cost e ≤ 1) (pe : ∀ e, G.pen e ≤ Q)
    {xs : List A} (le : xs.length ≤ d) :
    total G.cost xs ≤ d ∧ total G.pen xs ≤ (d : Int)*Q := by
  have a := budget _ 1 ce xs
  have b := budget _ Q pe xs
  rw [Int.mul_one] at a
  exact ⟨by omega,Int.le_trans b (Int.mul_le_mul_of_nonneg_right (by omega) (by omega))⟩

/-- In a component of directed diameter d, scale rational masses by
(2*d+1)*Q. The cost adjustment uses the resulting integer penalties.
Each edge may pay at most Q. Every negative simple cycle must pay
at least (2*d+1)*Q. No adjusted closed walk can then be negative. -/
theorem noNegativeAdjusted (d : Nat) (Q : Int) (hd : 0 < d) (hq : 0 < Q)
    (diam : G.Returns d) (ce : ∀ e, G.cost e ≤ 1)
    (nonneg : ∀ e, 0 ≤ G.pen e) (pe : ∀ e, G.pen e ≤ Q)
    (cov : G.Cover ((2*(d : Int)+1)*Q)) (u : V) (xs : List A)
    (p : G.Walk u xs u) : 0 ≤ total (G.adjusted Q) xs := by
  apply Classical.byContradiction; intro bad
  have neg : total (G.adjusted Q) xs < 0 := by omega
  obtain ⟨a,b,rfl,rot⟩ := rotateNegative _ _ neg
  have non := positive _ nonneg (a++b)
  rw [sumAdjusted] at neg
  have below : total G.cost (a++b) < 0 := by
    apply Classical.byContradiction; intro h
    have := Int.mul_nonneg (Int.le_of_lt hq) (Int.not_lt.mp h)
    omega
  have big := G.allCovered cov nonneg _ _ p below
  rw [Int.add_mul,Int.one_mul,Int.mul_assoc] at big
  have threshold : 0 < (d : Int)*Q := Int.mul_pos (by omega) hq
  rw [cat] at big
  obtain ⟨t,l,ht,nt,lo,hi⟩ :=
    firstCrossing G.pen Q pe (b++a) ((d : Int)*Q) threshold (by rw [cat]; omega)
  have negT := rot t l ht nt
  rw [sumAdjusted] at negT
  have cheaper : total G.cost t < -(d : Int) := by
    apply Classical.byContradiction; intro h
    have tmp := Int.mul_le_mul_of_nonneg_left (Int.not_lt.mp h) (Int.le_of_lt hq)
    rw [Int.mul_neg,Int.mul_comm Q] at tmp
    omega
  obtain ⟨v,ha,hb⟩ := G.splitWalk p
  have walk := G.join hb ha
  rw [ht] at walk
  obtain ⟨y,pt,_⟩ := G.splitWalk walk
  obtain ⟨q,back,length⟩ := diam v y t pt
  obtain ⟨pc,pp⟩ := G.boundedReturn d Q hq ce pe length
  have contradiction := G.allCovered cov nonneg _ _ (G.join pt back) (by rw [cat]; omega)
  rw [cat,Int.add_mul,Int.one_mul,Int.mul_assoc] at contradiction
  omega

private theorem leastInteger (P : Int → Prop) (B : Int) (lb : ∀ z, P z → B≤z)
    (some : ∃ x, P x) : ∃ y, P y ∧ ∀ z, P z → y≤z := by
  have go (n : Nat) : ∀ x, P x → x ≤ B+(n:Int) → ∃ y, P y ∧ ∀ z, P z → y≤z := by
    induction n with
    | zero =>
      intro x hx le
      exact ⟨x,hx,fun z hz => by have := lb z hz; omega⟩
    | succ n ih =>
      intro x hx le
      by_cases less : ∃ y, P y ∧ y < x
      · obtain ⟨y,hy,lt⟩ := less
        exact ih y hy (by omega)
      · exact ⟨x,hx,fun z hz => Int.not_lt.mp fun h => less ⟨z,hz,h⟩⟩
  obtain ⟨x,hx⟩ := some
  exact go (x-B).toNat x hx (by omega)

def Potential (w : A → Int) (p : V → Int) := ∀ e, p (G.dst e) ≤ p (G.src e)+w e

/-- Bounded returns provide a lower bound even for walks with repetitions.
The minimum is over all walks arriving at v, starting anywhere. -/
theorem feasible (d : Nat) (w : A → Int) (K : Int) (hk : 0≤K)
    (bound : ∀ e, w e ≤ K) (diam : G.Returns d)
    (ok : ∀ u xs, G.Walk u xs u → 0≤total w xs) : ∃ p, G.Potential w p := by
  let P := fun v z => ∃ u xs, G.Walk u xs v ∧ total w xs = z
  have mins : ∀ v, ∃ y, P v y ∧ ∀ z, P v z → y≤z := by
    intro v
    refine leastInteger (P v) (-((d:Int)*K)) ?_ ⟨0,v,[],.nil _,rfl⟩
    rintro z ⟨u,xs,walk,rfl⟩
    obtain ⟨ys,back,le⟩ := diam u v xs walk
    have a := ok _ _ (G.join walk back)
    have b := budget w K bound ys
    have c : (ys.length:Int)*K ≤ (d:Int)*K :=
      Int.mul_le_mul_of_nonneg_right (by omega) hk
    rw [cat] at a
    omega
  let p := fun v => Classical.choose (mins v)
  have spec : ∀ v, P v (p v) ∧ ∀ z, P v z → p v ≤ z :=
    fun v => Classical.choose_spec (mins v)
  refine ⟨p,?_⟩
  intro e
  obtain ⟨u,xs,h,eq⟩ := (spec (G.src e)).1
  apply (spec (G.dst e)).2
  refine ⟨u,xs++[e],G.join h (.cons e (.nil _)),?_⟩
  simp [eq]

def Survives (p : V → Int) (e : A) : Prop :=
  p (G.dst e) ≤ p (G.src e) + G.cost e

def deleted (p : V → Int) (e : A) : Int :=
  if p (G.dst e) ≤ p (G.src e) + G.cost e then 0 else 1

theorem safe (p : V → Int) {u v : V} {xs : List A}
    (walk : G.Walk u xs v) (kept : ∀ e ∈ xs, G.Survives p e) :
    p v ≤ p u + total G.cost xs := by
  induction walk with
  | nil => simp
  | cons e tail ih =>
    have first := kept e (by simp)
    unfold Survives at first
    have rest := ih fun a ha => kept a (List.mem_cons_of_mem _ ha)
    rw [push]
    omega

end Net

/-- Sum over the common offsets zero through n-1. -/
def offsets (n : Nat) (f : Int → Int) : Int :=
  total (fun i : Nat => f (i:Int)) (List.range n)

theorem offsetsStep (f : Int → Int) (n : Nat) :
    offsets (n+1) f = offsets n f + f n := by
  simp [offsets,List.range_succ]

theorem offsetsMono {f g : Int → Int} (n : Nat)
    (h : ∀ i, f i ≤ g i) : offsets n f ≤ offsets n g := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih =>
    rw [offsetsStep,offsetsStep]
    have := h (n:Int)
    omega

theorem offsetsAdd (n : Nat) (f g : Int → Int) :
    offsets n (fun i => f i + g i) = offsets n f + offsets n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [offsetsStep,offsetsStep,offsetsStep,ih]
    omega

theorem offsetsSub (n : Nat) (f g : Int → Int) :
    offsets n (fun i => f i - g i) = offsets n f - offsets n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [offsetsStep,offsetsStep,offsetsStep,ih]
    omega

theorem telescope (n : Nat) (f : Int → Int) :
    offsets n (fun i => f (i+1)-f i) = f n - f 0 := by
  induction n with
  | zero => simp [offsets]
  | succ n ih =>
    rw [offsetsStep,ih,Int.natCast_add,Int.natCast_one]
    omega

theorem offsetsZero (n : Nat) : offsets n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [offsetsStep,ih]; rfl

/-- Shifting the numerator by an integer m costs exactly m when
the floor differences are summed over all Q offsets. -/
theorem floorShift (Q : Nat) (pos : 0 < Q) (x : Int) (m : Int) (hm : 0≤m) :
    offsets Q (fun i => (x+i+m)/Q - (x+i)/Q) = m := by
  have go (t : Nat) : offsets Q (fun i => (x+i+(t:Int))/Q - (x+i)/Q) = (t:Int) := by
    induction t with
    | zero => simpa only [Int.natCast_zero,Int.add_zero,Int.sub_self] using offsetsZero Q
    | succ t ih =>
      let f := fun i : Int => (x+i+(t:Int))/Q
      have incr := telescope Q f
      have hf : f Q - f 0 = 1 := by
        unfold f
        rw [show x+(Q:Int)+(t:Int)=x+0+(t:Int)+(Q:Int) by omega,
            Int.add_ediv_of_dvd_right (Int.dvd_refl _), Int.ediv_self (by omega)]
        omega
      have eq : (fun i : Int => (x+i+((t+1:Nat):Int))/Q - (x+i)/Q) =
          fun i : Int => (f (i+1)-f i)+((x+i+(t:Int))/Q - (x+i)/Q) := by
        funext i
        unfold f
        rw [show x+i+((t+1:Nat):Int)=x+(i+1)+(t:Int) by omega]
        omega
      rw [eq,offsetsAdd,incr,hf,ih]
      omega
  simpa [Int.toNat_of_nonneg hm] using go m.toNat

theorem goodOffset (Q : Nat) (hq : 0 < Q) (f : Int → Int) (C : Int)
    (bound : offsets Q f ≤ C) :
    ∃ i : Nat, i < Q ∧ (Q:Int)*f i ≤ C := by
  apply Classical.byContradiction
  intro no
  have step (j : Nat) (h : j < Q) : C + 1 ≤ (Q:Int)*f j :=
    by have f' : ¬(Q:Int)*f j ≤ C := fun hj => no ⟨j,h,hj⟩; omega
  have lower (k : Nat) (hk : k ≤ Q) : (k:Int)*(C+1) ≤ (Q:Int)*offsets k f := by
    induction k with
    | zero => simp [offsets]
    | succ k ih =>
      have prev := ih (by omega)
      have more := step k (by omega)
      rw [offsetsStep,Int.mul_add (Q:Int),Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul]
      omega
  have t := Int.le_trans (lower Q (by omega))
    (Int.mul_le_mul_of_nonneg_left bound (show (0:Int)≤Q by omega))
  rw [Int.mul_add,Int.mul_one] at t
  omega

namespace Net
variable (G : Net V A)

def rounded (p : V → Int) (Q : Nat) (i : Int) (v : V) := (p v+i)/Q

theorem chargeOne (p : V → Int) (Q : Nat) (hq : 0 < Q)
    (hp : G.Potential (G.adjusted Q) p) (nonneg : ∀ e, 0 ≤ G.pen e) (e : A) :
    offsets Q (fun i => G.deleted (rounded p Q i) e) ≤ G.pen e := by
  have shift := floorShift Q hq (p (G.src e)) (G.pen e) (nonneg e)
  apply Int.le_trans _ (Int.le_of_eq shift)
  apply offsetsMono
  intro i
  have qpos : (0:Int)<Q := by omega
  have happy := hp e
  unfold adjusted at happy
  have order : p (G.dst e)+i ≤
      p (G.src e)+i+G.pen e + G.cost e*(Q:Int) := by
    rw [Int.mul_comm (G.cost e)]
    omega
  have atMost := Int.ediv_le_ediv qpos order
  rw [Int.add_ediv_of_dvd_right (Int.dvd_mul_left _ _),
      Int.mul_ediv_cancel _ (by omega)] at atMost
  have non := Int.ediv_le_ediv qpos (show p (G.src e)+i ≤ p (G.src e)+i+G.pen e from
    Int.le_add_of_nonneg_right (nonneg e))
  unfold deleted rounded
  split <;> omega

theorem chargeList (p : V → Int) (Q : Nat) (hq : 0 < Q)
    (hp : G.Potential (G.adjusted Q) p) (nonneg : ∀ e, 0 ≤ G.pen e)
    (es : List A) :
    offsets Q (fun i => total (G.deleted (rounded p Q i)) es) ≤ total G.pen es := by
  induction es with
  | nil => simp only [empty,offsetsZero,Int.le_refl]
  | cons e t ih =>
    simp only [push]
    rw [offsetsAdd]
    exact Int.add_le_add (G.chargeOne p Q hq hp nonneg e) ih

/-- Main statement for an arbitrary strongly connected part. Count edges
using the supplied list of physical indices. A common integer labeling
bounds the number of deleted arcs, and deleting exactly the violated
inequalities meets every negative closed walk. -/
theorem roundComponent (d Q : Nat) (hd : 0 < d) (hq : 0 < Q)
    (diam : G.Returns d) (ce : ∀ e, G.cost e ≤ 1)
    (nonneg : ∀ e, 0 ≤ G.pen e) (pe : ∀ e, G.pen e ≤ Q)
    (cov : G.Cover ((2*(d : Int)+1)*(Q:Int))) (es : List A) :
    ∃ lab : V → Int,
      (Q:Int)* total (G.deleted lab) es ≤ total G.pen es ∧
      ∀ u xs, G.Walk u xs u → total G.cost xs < 0 →
        ∃ e ∈ xs, G.deleted lab e=1 := by
  have ok := G.noNegativeAdjusted d Q hd (by omega) diam ce nonneg pe cov
  have bound (e : A) : G.adjusted Q e ≤ (Q:Int)+(Q:Int) := by
    have tmp := Int.mul_le_mul_of_nonneg_left (ce e) (show (0:Int)≤Q by omega)
    have := pe e
    unfold adjusted
    rw [Int.mul_one] at tmp
    omega
  obtain ⟨p,hp⟩ := G.feasible d _ _ (by omega) bound diam ok
  obtain ⟨i,_,paid⟩ := goodOffset Q hq _ _ (G.chargeList p Q hq hp nonneg es)
  refine ⟨rounded p Q i,paid,?_⟩
  intro u xs h bad
  apply Classical.byContradiction
  intro none
  have kept : ∀ e ∈ xs, G.Survives (rounded p Q i) e := by
    intro e he
    unfold Survives
    apply Classical.byContradiction
    intro fail
    exact none ⟨e,he,by unfold deleted; rw [ite_eq_right fail]⟩
  have := G.safe _ h kept
  omega

end Net
end CycleCore

#print axioms CycleCore.budget
#print axioms CycleCore.peak
#print axioms CycleCore.rotateNegative
#print axioms CycleCore.firstCrossing
#print axioms CycleCore.Net.join
#print axioms CycleCore.Net.splitWalk
#print axioms CycleCore.Net.allCovered
#print axioms CycleCore.Net.boundedReturn
#print axioms CycleCore.Net.noNegativeAdjusted
#print axioms CycleCore.Net.feasible
#print axioms CycleCore.Net.safe
#print axioms CycleCore.telescope
#print axioms CycleCore.floorShift
#print axioms CycleCore.goodOffset
#print axioms CycleCore.Net.chargeOne
#print axioms CycleCore.Net.chargeList
#print axioms CycleCore.Net.roundComponent

import CycleBound

/-!
A simple directed family with vertex layers of width b and s=b² pairs
of stages. One special arc per stage. The fractional cover has mass
2s/(s+1). Any list deleting fewer than s arcs misses a negative walk.
-/

namespace CycleCore.Ring
noncomputable section
open Classical

variable {A B : Type}

def grid (xs : List A) (ys : List B) : List (A × B) :=
  xs.flatMap fun x => ys.map fun y => (x,y)

@[simp] theorem memGrid (x : A) (y : B) (xs : List A) (ys : List B) :
    (x,y) ∈ grid xs ys ↔ x ∈ xs ∧ y ∈ ys := by
  simp [grid]

theorem distinctGrid {xs : List A} {ys : List B} (a : xs.Nodup) (b : ys.Nodup) :
    (grid xs ys).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x t ih =>
    change ((ys.map fun y => (x,y)) ++ grid t ys).Nodup
    rw [List.nodup_cons] at a
    apply List.nodup_append.mpr
    refine ⟨?_,ih a.2,?_⟩
    · apply List.pairwise_map.mpr
      exact List.Pairwise.imp (fun h eq => h (congrArg Prod.snd eq)) b
    · intro u hu v hv eq
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hu
      subst v
      exact a.1 ((memGrid _ _ _ _).mp hv).1

@[simp] theorem gridSize (xs : List A) (ys : List B) :
    (grid xs ys).length=xs.length*ys.length := by
  induction xs with
  | nil => simp [grid]
  | cons a s ih =>
    change ((ys.map fun y => (a,y)) ++ grid s ys).length=_
    simp [ih,Nat.succ_mul,Nat.add_comm]

theorem sumGrid (xs : List A) (ys : List B) (g : A × B → Int) :
    total g (grid xs ys) = total (fun a => total (fun b => g (a,b)) ys) xs := by
  induction xs with
  | nil => rfl
  | cons a s ih =>
    change total g ((ys.map fun y => (a,y)) ++ grid s ys)=_
    rw [cat,ih,push]
    simp only [total,List.map_map,Function.comp_def]

theorem constant (xs : List A) (x : Int) :
    total (fun _ => x) xs=xs.length*x := by
  induction xs with
  | nil => simp
  | cons e t ih =>
    rw [push,ih,List.length_cons,Int.natCast_add,Int.add_mul]
    simp [Int.add_comm]

theorem atMostOne (xs : List A) (P : A → Prop)
    (distinct : xs.Nodup) (unique : ∀ x y, P x → P y → x=y) :
    number xs P ≤ 1 := by
  induction xs with
  | nil => exact (show (0:Int) ≤ 1 by decide)
  | cons x t ih =>
    rw [List.nodup_cons] at distinct
    unfold number at *
    rw [push]
    by_cases h : P x
    · have lo : total (fun i => bit (P i)) t ≤ total (fun _ => 0) t := by
        apply totalMono
        intro i hi
        have notP : ¬P i := fun p => distinct.1 ((unique i x p h) ▸ hi)
        rw [bitZero notP]; exact Int.le_refl _
      rw [zeros] at lo
      rw [bitPos h]
      omega
    · rw [bitZero h,Int.zero_add]
      exact ih distinct.2

theorem single (xs : List A) (a : A) (ha : a ∈ xs) (h : xs.Nodup) :
    number xs (fun x => x=a) = 1 := by
  exact Int.le_antisymm (atMostOne xs _ h (fun x y p q => p.trans q.symm))
    (hasOne xs ha rfl)

inductive Phase | left | first | toll | right | second | last
deriving DecidableEq

open Phase
def six := [left,first,toll,right,second,last]
theorem inSix (p : Phase) : p ∈ six := by cases p <;> decide
theorem nodupSix : six.Nodup := by decide

abbrev Layer (s : Nat) := Fin s × Phase
abbrev Point (s b : Nat) := Layer s × Fin b
abbrev Arc (s b : Nat) := Layer s × (Fin b × Fin b)

def vertices (s b : Nat) := grid (grid (List.finRange s) six) (List.finRange b)
def arcs (s b : Nat) :=
  grid (grid (List.finRange s) six) (grid (List.finRange b) (List.finRange b))

variable {s b : Nat}

theorem containsV (v : Point s b) : v ∈ vertices s b := by
  rcases v with ⟨⟨i,j⟩,x⟩
  simp only [vertices,memGrid,List.mem_finRange,inSix,and_self]
theorem containsE (e : Arc s b) : e ∈ arcs s b := by
  rcases e with ⟨⟨i,j⟩,x,y⟩
  simp only [arcs,memGrid,List.mem_finRange,inSix,and_self]
theorem uniqueV (s b : Nat) : (vertices s b).Nodup :=
  distinctGrid (distinctGrid (List.nodup_finRange _) nodupSix) (List.nodup_finRange _)
theorem uniqueE (s b : Nat) : (arcs s b).Nodup :=
  distinctGrid (distinctGrid (List.nodup_finRange _) nodupSix)
    (distinctGrid (List.nodup_finRange _) (List.nodup_finRange _))
theorem sizes (s b : Nat) :
    (vertices s b).length=s*6*b ∧ (arcs s b).length=s*6*(b*b) := by
  simp only [vertices,arcs,gridSize,List.length_finRange]
  exact ⟨rfl,rfl⟩

variable [NeZero s] [NeZero b]

def next (i : Fin s) : Fin s := if h : i.val+1<s then ⟨i.val+1,h⟩ else 0

def advance (a : Layer s) : Layer s :=
  match a with
  | (i,left) => (i,first)
  | (i,first) => (i,toll)
  | (i,toll) => (i,right)
  | (i,right) => (i,second)
  | (i,second) => (i,last)
  | (i,last) => (next i,left)

def mark (e : Arc s b) : Int :=
  match e.1.2 with
  | first | second => bit (e.2 = (0,0))
  | _ => 0

def fee (e : Arc s b) : Int := if e.1.2 = toll then 1 else 0

def G (s b : Nat) [NeZero s] [NeZero b] : Net (Point s b) (Arc s b) where
  src := fun e => (e.1,e.2.1)
  dst := fun e => (advance e.1,e.2.2)
  cost := fun e => fee e - mark e
  pen := mark

theorem sparse (s b : Nat) [NeZero s] [NeZero b] : (G s b).Multiplicity (arcs s b) 1 := by
  intro u v
  apply atMostOne _ _ (uniqueE s b)
  intro e f p q
  have g : (G s b).src e=(G s b).src f := p.1.trans q.1.symm
  have h : (G s b).dst e=(G s b).dst f := p.2.trans q.2.symm
  have a := congrArg Prod.fst g
  have b1 := congrArg Prod.snd g
  have b2 := congrArg Prod.snd h
  exact Prod.ext a (Prod.ext b1 b2)


theorem simpleArcs (e : Arc s b) : (G s b).src e ≠ (G s b).dst e := by
  rcases e with ⟨⟨i,k⟩,u,v⟩
  cases k <;> simp [G,advance]

theorem weights (e : Arc s b) : -1 ≤ (G s b).cost e ∧ (G s b).cost e ≤ 1 ∧
    0≤(G s b).pen e ∧ (G s b).pen e≤1 := by
  rcases e with ⟨⟨i,k⟩,u,v⟩
  have z := bitRange ((u,v) = ((0:Fin b),0))
  cases k <;> simp only [G,fee,mark] <;> split <;> omega

theorem totalMass (s b : Nat) [NeZero s] [NeZero b] :
    total (G s b).pen (arcs s b)=2*(s:Int) := by
  let ys := grid (List.finRange b) (List.finRange b)
  have a : number ys (fun x => x=(0,0))=1 := single _ _
    (by simp [ys,List.mem_finRange]) (distinctGrid (List.nodup_finRange _) (List.nodup_finRange _))
  have m (i : Fin s) : total (fun j => total (fun p => mark ((i,j),p)) ys) six = 2 := by
    unfold number at a
    simp only [six,push,empty,mark,zeros]
    rw [a]
    decide
  change total mark (grid (grid (List.finRange s) six) ys) = _
  rw [sumGrid,sumGrid]
  simp only [m,constant,List.length_finRange]
  omega

def wrap (e : Arc s b) : Int :=
  if e.1.2 = last ∧ e.1.1.val+1=s then 1 else 0

def height (u : Point s b) : Int :=
  6*(u.1.1.val:Int) +
    match u.1.2 with
    | left => 0
    | first => 1
    | toll => 2
    | right => 3
    | second => 4
    | last => 5

def level (u : Point s b) : Int :=
  (u.1.1.val:Int) +
    match u.1.2 with
    | right | second | last => 1
    | _ => 0

theorem steps (a : Arc s b) :
    height ((G s b).src a)+1=height ((G s b).dst a)+6*(s:Int)*wrap a ∧
    level ((G s b).src a)+fee a=level ((G s b).dst a)+(s:Int)*wrap a := by
  rcases a with ⟨⟨i,k⟩,x,y⟩
  cases k <;> simp [height,level,G,wrap,fee,advance,next] <;> try omega
  by_cases t : i.val + 1 < s
  · have z : i.val + 1 ≠ s := by omega
    simp [t,z]
    omega
  · have z : i.val + 1 = s := by omega
    simp [z]
    omega

theorem telescope {u v : Point s b} {xs : List (Arc s b)} (path : (G s b).Walk u xs v) :
    height u + xs.length = height v + 6*(s:Int)*total wrap xs ∧
    level u + total fee xs = level v + (s:Int)*total wrap xs := by
  induction path with
  | nil => simp
  | cons e rest ih =>
    have := steps e
    simp only [push,List.length_cons,Int.natCast_succ,Int.mul_add]
    omega

theorem sumCost (xs : List (Arc s b)) :
    total (G s b).cost xs = total fee xs - total (G s b).pen xs := by
  induction xs with
  | nil => rfl
  | cons e t ih =>
    rw [push,push,push,ih]
    change fee e - mark e + _ = _ - (mark e + _)
    omega

/-- Any negative walk completes at least one lap. It needs s+1 marks. -/
theorem LP (s b : Nat) [NeZero s] [NeZero b] : (G s b).Cover ((s:Int)+1) := by
  intro u xs walk simple neg
  have pos : 0 < xs.length := List.length_pos_iff.mpr simple.1
  obtain ⟨h,l⟩ := telescope walk
  have paid : 1 ≤ total wrap xs := by
    apply Classical.byContradiction
    intro no
    have t := Int.mul_le_mul_of_nonneg_left (show total wrap xs ≤ 0 by omega)
      (show (0:Int)≤6*(s:Int) by omega)
    rw [Int.mul_zero] at t
    omega
  have bnd := Int.mul_le_mul_of_nonneg_left paid (show (0:Int)≤s by omega)
  rw [Int.mul_one] at bnd
  rw [sumCost] at neg
  omega


/-- A single pair of coordinates specifies a full reference lap. -/
def key (e : Arc s b) : Fin b × Fin b :=
  match e.1.2 with
  | left | toll | second => e.2
  | first | right | last => (e.2.2,e.2.1)

def cell (a : Layer s) : Fin s × Bool :=
  (a.1, match a.2 with
    | left | first | toll => false
    | right | second | last => true)

theorem fresh (xs : List A) (all : List B) (d : all.Nodup)
    (small : xs.length < all.length) (k : A → B) : ∃ y, y∈all ∧ y∉xs.map k := by
  apply Classical.byContradiction
  intro h
  have sub : all ⊆ xs.map k := fun y hy =>
    Classical.byContradiction fun no => h ⟨y,hy,no⟩
  have := d.length_le_of_subset sub
  rw [List.length_map] at this
  omega

def part (i : Fin s) (x y : Fin b) (l r : Prop) : List (Arc s b) :=
  let a := if l then y else 0
  let b' := if l then x else 0
  let c := if r then x else 0
  let d := if r then y else 0
  [((i,left),x,a), ((i,first),a,b'), ((i,toll),b',y),
   ((i,right),y,c), ((i,second),c,d), ((i,last),d,x)]

theorem partWalk (i : Fin s) (x y : Fin b) (l r : Prop) :
    (G s b).Walk ((i,left),x) (part i x y l r) ((next i,left),x) := by
  unfold part
  dsimp only
  refine Net.Walk.cons (G:=G s b) ((i,left),x,if l then y else 0) ?_
  refine Net.Walk.cons (G:=G s b) ((i,first),if l then y else 0,if l then x else 0) ?_
  refine Net.Walk.cons (G:=G s b) ((i,toll),if l then x else 0,y) ?_
  refine Net.Walk.cons (G:=G s b) ((i,right),y,if r then x else 0) ?_
  refine Net.Walk.cons (G:=G s b) ((i,second),if r then x else 0,if r then y else 0) ?_
  refine Net.Walk.cons (G:=G s b) ((i,last),if r then y else 0,x) ?_
  exact .nil _

theorem partCost (i : Fin s) (x y : Fin b) (l r : Prop) :
    total (G s b).cost (part i x y l r) ≤ bit l + bit r - 1 := by
  have t := bitRange ((y,x)=((0:Fin b),0))
  have u := bitRange ((x,y)=((0:Fin b),0))
  by_cases h : l <;> by_cases k : r <;>
    simp [part,h,k,G,fee,mark,bit] at * <;> split <;> grind

omit [NeZero s] in
theorem cleanPart (bad : List (Fin s × Bool)) (x y : Fin b)
    (i : Fin s) {e : Arc s b}
    (mem : e ∈ part i x y ((i,false) ∈ bad) ((i,true) ∈ bad))
    (hit : cell e.1 ∈ bad) : key e=(x,y) := by
  simp only [part,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [cell] at hit <;> simp [key,hit]

def cursor (s : Nat) [NeZero s] (j : Nat) : Fin s :=
  if h : j<s then ⟨j,h⟩ else 0

theorem progress (s : Nat) [NeZero s] (i : Nat) (lt : i<s) :
    next (cursor s i) = cursor s (i+1) := by
  by_cases le : i+1<s <;> simp [cursor,next,lt,le]

def route (bad : List (Fin s × Bool)) (x y : Fin b) (j : Nat) :=
  let i := cursor s j
  part i x y ((i,false)∈bad) ((i,true)∈bad)

def lap (bad : List (Fin s × Bool)) (x y : Fin b) (m : Nat) :=
  (List.range m).flatMap (route bad x y)

theorem partialWalk (bad : List (Fin s × Bool)) (x y : Fin b) (m : Nat) (le : m≤s) :
    (G s b).Walk ((cursor s 0,left),x) (lap bad x y m) ((cursor s m,left),x) := by
  induction m with
  | zero => exact .nil _
  | succ m ih =>
    unfold lap
    rw [List.range_succ,List.flatMap_append]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
    rw [← progress s m le]
    exact (G s b).join (ih (by omega)) (partWalk _ _ _ _ _)

theorem closed (bad : List (Fin s × Bool)) (x y : Fin b) :
    (G s b).Walk ((0,left),x) (lap bad x y s) ((0,left),x) := by
  have h := partialWalk bad x y s (Nat.le_refl _)
  have p : cursor s 0=0 := by apply Fin.ext; simp [cursor]
  have q : cursor s s=0 := by simp [cursor]
  rwa [p,q] at h


omit [NeZero s] in
theorem charge (bad : List (Fin s × Bool)) (i : Fin s) :
    bit ((i,false)∈bad) + bit ((i,true)∈bad) ≤
    number bad (fun x => x.1.val=i.val) := by
  let p := fun x : Fin s × Bool => x=(i,false)
  let q := fun x : Fin s × Bool => x=(i,true)
  have a : bit ((i,false)∈bad) ≤ number bad p := by
    by_cases h : (i,false)∈bad
    · rw [bitPos h]; exact hasOne bad h rfl
    · rw [bitZero h]; exact numZero _ _
  have c : bit ((i,true)∈bad) ≤ number bad q := by
    by_cases h : (i,true)∈bad
    · rw [bitPos h]; exact hasOne bad h rfl
    · rw [bitZero h]; exact numZero _ _
  apply Int.le_trans (Int.add_le_add a c)
  unfold number
  rw [← together]
  apply totalMono
  rintro ⟨j,b⟩ _
  cases b <;> by_cases h : j=i <;> simp [p,q,bit,h,Fin.val_inj]

theorem lapCost (bad : List (Fin s × Bool)) (x y : Fin b) (m : Nat) (le : m≤s) :
    total (G s b).cost (lap bad x y m) ≤ number bad (fun i => i.1.val<m)-(m:Int) := by
  induction m with
  | zero =>
    change (0:Int)≤_
    have := numZero bad (fun i => i.1.val<0)
    omega
  | succ j ih =>
    have k := ih (by omega)
    have inc := numAdd bad (P:=fun i => i.1.val<j) (Q:=fun i => i.1.val<j+1)
      (fun _ _ h => by omega)
    have fn : (fun i : Fin s × Bool => i.1.val<j+1 ∧ ¬i.1.val<j)=
        (fun i : Fin s × Bool => i.1.val=j) := by
      funext i; apply propext; omega
    rw [fn] at inc
    have fee' : total (G s b).cost (route bad x y j) ≤
        number bad (fun i => i.1.val=j)-1 := by
      let t := cursor s j
      have ht : t.val=j := by simp [t,cursor,show j<s by omega]
      have h := charge bad t
      rw [ht] at h
      exact Int.le_trans (partCost t x y ((t,false)∈bad) ((t,true)∈bad))
        (Int.sub_le_sub_right h 1)
    unfold lap at *
    rw [List.range_succ,List.flatMap_append,cat]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
    omega

/-- Act on both halves of a stage using a clean reference position
whenever a deleted arc could interfere. Each deleted cell costs one. -/
theorem escape (bad : List (Fin s × Bool)) (x y : Fin b)
    (ban : Arc s b → Prop) (affects : ∀ e, ban e → cell e.1 ∈ bad)
    (spare : ∀ e, ban e → key e≠(x,y)) (size : bad.length < s) :
    ∃ v xs, (G s b).Walk v xs v ∧ total (G s b).cost xs < 0 ∧
      ∀ e ∈ xs, ¬ban e := by
  have deficit := lapCost bad x y s (Nat.le_refl _)
  have upper := numComplement bad (fun i => i.1.val<s)
  have nn := numZero bad (fun i => ¬i.1.val<s)
  refine ⟨_,_,closed bad x y,by omega,?_⟩
  intro e hem he
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hem
  exact spare e he (cleanPart bad x y (cursor s j) hj (affects e he))

theorem missArc (D : List (Arc s b)) (small : D.length<s) (fit : s≤b*b) :
    ∃ v xs, (G s b).Walk v xs v ∧ total (G s b).cost xs < 0 ∧
      ∀ e ∈ xs, e∉D := by
  let all := grid (List.finRange b) (List.finRange b)
  have sz : D.length < all.length := by simp [all]; omega
  obtain ⟨⟨x,y⟩,_,free⟩ := fresh D all
    (distinctGrid (List.nodup_finRange _) (List.nodup_finRange _)) sz key
  exact escape (D.map (fun e => cell e.1)) x y (fun e => e∈D)
    (fun e he => List.mem_map.mpr ⟨e,he,rfl⟩)
    (fun e he eq => free (List.mem_map.mpr ⟨e,he,eq⟩))
    (by simpa using small)

theorem missVertex (D : List (Point s b)) (small : D.length<s) (fit : s≤b) :
    ∃ v xs, (G s b).Walk v xs v ∧ total (G s b).cost xs < 0 ∧
      ∀ e ∈ xs, (G s b).src e∉D := by
  obtain ⟨x,_,free⟩ := fresh D (List.finRange b) (List.nodup_finRange _)
    (by rw [List.length_finRange]; omega) Prod.snd
  apply escape (D.map (fun v => cell v.1)) x x (fun e => (G s b).src e ∈ D)
  · intro e he
    exact List.mem_map.mpr ⟨_,he,rfl⟩
  · intro e he eq
    have h : ((G s b).src e).2=x := by
      rcases e with ⟨⟨i,k⟩,a,c⟩
      cases k <;> simp [G,key] at * <;> grind
    exact free (List.mem_map.mpr ⟨_,he,h⟩)
  · simpa using small


/-- A negative closed walk avoiding a given predicate has a simple such
constituent, even with parallel arcs. -/
theorem extract {G' : Net A B} {v : A} {xs : List B} {ok : B → Prop}
    (walk : G'.Walk v xs v) (bad : total G'.cost xs < 0)
    (all : ∀ e ∈ xs, ok e) :
    ∃ w ys, G'.Walk w ys w ∧ G'.Simple ys ∧ total G'.cost ys < 0 ∧
      ∀ e ∈ ys, ok e := by
  have go (m : Nat) : ∀ w ys, (ys : List B).length ≤ m →
      G'.Walk w ys w → total G'.cost ys < 0 → (∀ e ∈ ys, ok e) →
      ∃ z p, G'.Walk z p z ∧ G'.Simple p ∧ total G'.cost p < 0 ∧ ∀ e ∈ p, ok e := by
    induction m with
    | zero =>
      intro w ys h _ neg
      have eq : ys=[] := List.length_eq_zero_iff.mp (by omega)
      simp [eq] at neg
    | succ m ih =>
      intro w ys h path neg kept
      by_cases hs : G'.Simple ys
      · exact ⟨_,_,path,hs,neg,kept⟩
      have nz : ys≠[] := by intro eq; simp [eq] at neg
      have ex := Classical.byContradiction (fun hn => hs ⟨nz,hn⟩)
      obtain ⟨i,j,a,b,c,rfl,aa,bb,cc,nb,nac⟩ := ex
      have bp := List.length_pos_iff.mpr nb
      have ap := List.length_pos_iff.mpr nac
      simp only [List.length_append] at h ap
      rw [cat,cat] at neg
      by_cases bneg : total G'.cost b < 0
      · exact ih j b (by omega) bb bneg (fun e he => kept e (by simp [he]))
      · refine ih i (a++c) (by rw [List.length_append]; omega)
          (G'.join aa cc) (by rw [cat]; omega) ?_
        intro e he
        exact kept e (by simp only [List.mem_append] at *; grind)
  exact go xs.length v xs (by omega) walk bad all

def levelCost (x : Point s b) : Int :=
  match x.1.2 with
  | right | second => 1
  | _ => 0

def firstOnly (e : Arc s b) : Int :=
  match e.1.2 with
  | first => bit (e.2=(0,0))
  | _ => 0

theorem optimalLabel (e : Arc s b) : (G s b).deleted levelCost e = firstOnly e := by
  rcases e with ⟨⟨i,k⟩,x,y⟩
  cases k <;> by_cases a : (x,y)=((0:Fin b),0) <;>
    simp only [G,Net.deleted,advance,levelCost,firstOnly,fee,mark] <;>
    simp [bit,a] <;> grind

theorem fixedCost (s b : Nat) [NeZero s] [NeZero b] :
    total ((G s b).deleted levelCost) (arcs s b)=s := by
  let ys := grid (List.finRange b) (List.finRange b)
  have a : number ys (fun x => x=(0,0))=1 := single _ _
    (by simp [ys,List.mem_finRange]) (distinctGrid (List.nodup_finRange _) (List.nodup_finRange _))
  have m (i : Fin s) : total (fun j => total (fun p => firstOnly ((i,j),p)) ys) six = 1 := by
    unfold number at a
    simp only [six,push,empty,firstOnly,zeros]
    rw [a]
    decide
  rw [show (G s b).deleted levelCost=firstOnly from funext optimalLabel]
  change total firstOnly (grid (grid (List.finRange s) six) ys) = _
  rw [sumGrid,sumGrid]
  simp only [m,constant,List.length_finRange,Int.mul_one]

def vertexMass (v : Point s b) : Int :=
  match v.1.2 with
  | first | second => bit (v.2=0)
  | _ => 0

omit [NeZero s] in
theorem vMass (s b : Nat) [NeZero b] :
    total vertexMass (vertices s b)=2*(s:Int) := by
  have a := single (List.finRange b) 0 (List.mem_finRange _) (List.nodup_finRange _)
  have m (i : Fin s) : total
      (fun j => total (fun p : Fin b => vertexMass ((i,j),p)) (List.finRange b)) six = 2 := by
    unfold number at a
    simp only [six,push,empty,vertexMass,zeros]
    rw [a]
    decide
  unfold vertices
  rw [sumGrid,sumGrid]
  simp only [m,constant,List.length_finRange]
  omega

theorem vertexLP (s b : Nat) [NeZero s] [NeZero b] :
    ∀ u xs, (G s b).Walk u xs u → (G s b).Simple xs →
      total (G s b).cost xs < 0 →
      (s:Int)+1 ≤ total (fun e => vertexMass ((G s b).src e)) xs := by
  intro u xs h simpC neg
  apply Int.le_trans (LP s b u xs h simpC neg)
  apply totalMono
  rintro ⟨⟨i,k⟩,x,y⟩ _
  cases k <;> simp [G,mark,vertexMass,bit] <;> grind

/-- A diagonal bit per vertex realizes every arc gain with a binary
off-diagonal cost. Thus the directed family is row-sign consistent. -/
def referenceBit (v : Point s b) : Int := vertexMass v

theorem binary (e : Arc s b) :
    let c := referenceBit ((G s b).src e)
    0≤c ∧ c≤1 ∧ 0≤c+(G s b).cost e ∧ c+(G s b).cost e≤1 := by
  rcases e with ⟨⟨i,k⟩,x,y⟩
  cases k <;> simp [G,mark,fee,referenceBit,vertexMass,bit] <;> grind


def hits (s b : Nat) [NeZero s] [NeZero b] (ban : Arc s b → Prop) :=
  ∀ u xs, (G s b).Walk u xs u → (G s b).Simple xs →
    total (G s b).cost xs < 0 → ∃ e ∈ xs, ban e

theorem sufficient (ban : Arc s b → Prop)
    (block : ∀ e, (G s b).deleted levelCost e=1 → ban e) :
    hits s b ban := by
  intro u xs path _ neg
  apply Classical.byContradiction
  intro bad
  have keep : ∀ e ∈ xs, (G s b).Survives levelCost e := by
    intro e he
    unfold Net.Survives
    apply Classical.byContradiction
    intro no
    exact bad ⟨e,he,block e (by unfold Net.deleted; rw [ite_eq_right no])⟩
  have := (G s b).safe _ path keep
  omega

theorem arcOpt (s b : Nat) [NeZero s] [NeZero b] (size : s≤b*b) :
    (∃ D : List (Arc s b), D.length=s ∧ hits s b (fun e => e∈D)) ∧
    (∀ D : List (Arc s b), hits s b (fun e => e∈D) → s≤D.length) := by
  constructor
  · let P := fun e => (G s b).deleted levelCost e=1
    have eq : (fun e => bit (P e)) = (G s b).deleted levelCost := by
      funext e
      unfold P
      unfold Net.deleted
      split <;> simp [bit]
    refine ⟨keep (arcs s b) P,?_,sufficient _ ?_⟩
    · have h := keepLength (arcs s b) P
      unfold number at h
      rw [eq,fixedCost] at h
      omega
    · intro e he
      exact (inKeep _ _ _).mpr ⟨containsE _,he⟩
  · intro D h
    by_cases a : D.length<s
    · obtain ⟨u,xs,t,neg,unhit⟩ := missArc D a size
      obtain ⟨v,ys,walk,simple,negative,none⟩ := extract t neg unhit
      obtain ⟨e,he,banned⟩ := h v ys walk simple negative
      exact False.elim (none e he banned)
    · omega

def selected (v : Point s b) := v.1.2=first ∧ v.2=0

omit [NeZero s] in
theorem numSelected (s b : Nat) [NeZero b] : number (vertices s b) selected=s := by
  have a := single (List.finRange b) 0 (List.mem_finRange _) (List.nodup_finRange _)
  have one (i : Fin s) : total
      (fun j => total (fun p : Fin b => bit (selected ((i,j),p))) (List.finRange b)) six = 1 := by
    unfold number at a
    have off : bit False=0 := bitZero (by simp)
    simp [selected,six,off,zeros,show total (fun x : Fin b => bit (x=0)) (List.finRange b)=1 from a]
  unfold vertices number
  rw [sumGrid,sumGrid]
  simp only [one,constant,List.length_finRange,Int.mul_one]

theorem vertexOpt (s b : Nat) [NeZero s] [NeZero b] (size : s≤b) :
    (∃ D : List (Point s b), D.length=s ∧ hits s b (fun e => (G s b).src e ∈ D)) ∧
    (∀ D : List (Point s b), hits s b (fun e => (G s b).src e ∈ D) → s≤D.length) := by
  constructor
  · refine ⟨keep (vertices s b) selected,?_,sufficient _ ?_⟩
    · have h := keepLength (vertices s b) selected
      rw [numSelected] at h
      omega
    · intro e he
      rw [optimalLabel] at he
      apply (inKeep _ _ _).mpr
      refine ⟨containsV _,?_⟩
      rcases e with ⟨⟨i,k⟩,x,y⟩
      cases k <;> simp [G,selected,firstOnly,bit] at * <;> grind
  · intro D h
    by_cases a : D.length<s
    · obtain ⟨u,xs,t,neg,unhit⟩ := missVertex D a size
      obtain ⟨v,ys,walk,simple,negative,none⟩ := extract t neg unhit
      obtain ⟨e,he,banned⟩ := h v ys walk simple negative
      exact False.elim (none e he banned)
    · omega

/-- On 6b³ vertices and 6b⁴ arcs the integral arc optimum is b²
while the displayed nonnegative cover has mass 2b²/(b²+1). -/
theorem arcGap (b : Nat) [NeZero b] :
    let s := b*b
    (vertices s b).length=6*b*b*b ∧ (arcs s b).length=6*b*b*b*b ∧
    total (G s b).pen (arcs s b)=2*(s:Int) ∧
    (G s b).Cover ((s:Int)+1) ∧
    (∃ D : List (Arc s b), D.length=s ∧ hits s b (fun e => e∈D)) ∧
    (∀ D : List (Arc s b), hits s b (fun e => e∈D) → s≤D.length) := by
  dsimp only
  have z := sizes (b*b) b
  exact ⟨by rw [z.1]; grind,by rw [z.2]; grind,totalMass _ _,LP _ _,arcOpt _ _ (by omega)⟩

/-- On 6b² vertices the integral vertex optimum is b while the
displayed nonnegative cover has mass 2b/(b+1). Vertex incidence
on cycles is counted by the outgoing arcs. -/
theorem vertexGap (b : Nat) [NeZero b] :
    (vertices b b).length=6*b*b ∧
    total vertexMass (vertices b b)=2*(b:Int) ∧
    (∀ u xs, (G b b).Walk u xs u → (G b b).Simple xs →
      total (G b b).cost xs<0 →
      (b:Int)+1 ≤ total (fun e => vertexMass ((G b b).src e)) xs) ∧
    (∃ D : List (Point b b), D.length=b ∧ hits b b (fun e => (G b b).src e∈D)) ∧
    (∀ D : List (Point b b), hits b b (fun e => (G b b).src e∈D) → b≤D.length) := by
  exact ⟨by rw [(sizes b b).1]; grind,vMass _ _,vertexLP _ _,vertexOpt _ _ (by omega)⟩

end
end CycleCore.Ring

#print axioms CycleCore.Ring.uniqueV
#print axioms CycleCore.Ring.uniqueE
#print axioms CycleCore.Ring.containsV
#print axioms CycleCore.Ring.containsE
#print axioms CycleCore.Ring.simpleArcs
#print axioms CycleCore.Ring.sparse
#print axioms CycleCore.Ring.weights
#print axioms CycleCore.Ring.binary
#print axioms CycleCore.Ring.totalMass
#print axioms CycleCore.Ring.LP
#print axioms CycleCore.Ring.vertexLP
#print axioms CycleCore.Ring.partWalk
#print axioms CycleCore.Ring.lapCost
#print axioms CycleCore.Ring.escape
#print axioms CycleCore.Ring.arcOpt
#print axioms CycleCore.Ring.vertexOpt
#print axioms CycleCore.Ring.arcGap
#print axioms CycleCore.Ring.vertexGap

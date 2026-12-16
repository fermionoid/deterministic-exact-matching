import Init

/-!
The integer alphabet and the local counting lemma for the Pfaffian test.
All comparisons are over the integers, after clearing denominators.
-/
namespace Palette

def label (m i : Int) := i + m*i*i
def inRange (s i : Int) := 1 ≤ i ∧ i ≤ s
def large (s m : Int) := 2*s*s < m ∧ 2*s < m ∧ 0 < m

theorem largeBase (s : Int) (pos : 1 ≤ s) : large s (2*s*s+1) := by
  have g := Int.mul_nonneg (show 0 ≤ 2*s by omega) (show 0 ≤ s-1 by omega)
  rw [Int.mul_sub, Int.mul_one] at g
  unfold large
  omega

theorem productBound (s x y : Int) (a : -s ≤ x ∧ x ≤ s)
    (b : -s ≤ y ∧ y ≤ s) : -(s*s) ≤ x*y ∧ x*y ≤ s*s := by
  have p := Int.mul_nonneg (show 0 ≤ s+x by omega) (show 0 ≤ s+y by omega)
  have q := Int.mul_nonneg (show 0 ≤ s-x by omega) (show 0 ≤ s-y by omega)
  have r := Int.mul_nonneg (show 0 ≤ s+x by omega) (show 0 ≤ s-y by omega)
  have t := Int.mul_nonneg (show 0 ≤ s-x by omega) (show 0 ≤ s+y by omega)
  have L : (s+x)*(s+y)+(s-x)*(s-y) = 2*(s*s)+2*(x*y) := by grind
  have U : (s+x)*(s-y)+(s-x)*(s+y) = 2*(s*s)-2*(x*y) := by grind
  omega

theorem smallMultiple {m x z : Int} (pos : m > 0) (lo : -m < x)
    (hi : x < m) (eq : x = m*z) : x = 0 := by
  by_cases hz : z = 0
  · simp [eq,hz]
  by_cases h : z > 0
  · have t := Int.mul_le_mul_of_nonneg_left (show 1 ≤ z by omega) (Int.le_of_lt pos)
    rw [Int.mul_one] at t
    omega
  · have t := Int.mul_le_mul_of_nonneg_left (show z ≤ -1 by omega) (Int.le_of_lt pos)
    simp only [Int.mul_neg,Int.mul_one] at t
    omega

theorem diff (m i j : Int) :
    label m i - label m j = (i-j)*(1+m*(i+j)) := by
  unfold label
  grind

theorem injective {m i j : Int} (pos : 0 < m) (x : 1 ≤ i) (y : 1 ≤ j)
    (eq : label m i = label m j) : i = j := by
  have a := Int.mul_pos pos (show 0 < i+j by omega)
  have b := diff m i j
  have c := Int.mul_eq_zero.mp (show (i-j)*(1+m*(i+j)) = 0 by omega)
  omega

theorem factors {m p q x y u v : Int} (pos : m > 0)
    (lo : -m < p-q) (hi : p-q < m)
    (eq : p*((1+m*x)*(1+m*y)) = q*((1+m*u)*(1+m*v))) : p=q := by
  have e : p-q = m*(q*(u+v+m*u*v) - p*(x+y+m*x*y)) := by
    have h : p*((1+m*x)*(1+m*y))-q*((1+m*u)*(1+m*v)) =
        p-q - m*(q*(u+v+m*u*v) - p*(x+y+m*x*y)) := by grind
    omega
  have := smallMultiple pos lo hi e
  omega

theorem factorSums {m x y u v : Int} (pos : m > 0)
    (lo : -m < x+y-(u+v)) (hi : x+y-(u+v) < m)
    (eq : (1+m*x)*(1+m*y) = (1+m*u)*(1+m*v)) :
    x+y=u+v ∧ x*y=u*v := by
  have e : x+y-(u+v)=m*(u*v-x*y) := by
    apply Int.eq_of_mul_eq_mul_left (show m≠0 by omega)
    grind
  have z := smallMultiple pos lo hi e
  have q := Int.mul_eq_zero.mp (show m*(u*v-x*y)=0 by omega)
  omega

theorem triple {s m i j k a b c : Int} (big : large s m)
    (hi : inRange s i) (hj : inRange s j) (hk : inRange s k)
    (ha : inRange s a) (hb : inRange s b) (hc : inRange s c)
    (ij : i ≠ j) (jk : j ≠ k) (ac : a ≠ c)
    (eq : (label m i-label m j)*(label m a-label m c) =
      (label m i-label m k)*(label m a-label m b)) :
    i=a ∧ j=b ∧ k=c := by
  unfold inRange at *
  obtain ⟨m1,m2,m3⟩ := big
  have double : 2*s*s = 2*(s*s) := by grind
  have p := productBound s (i-j) (a-c) (by omega) (by omega)
  have q := productBound s (i-k) (a-b) (by omega) (by omega)
  simp only [diff] at eq
  have e : (i-j)*(a-c)*((1+m*(i+j))*(1+m*(a+c))) =
        (i-k)*(a-b)*((1+m*(i+k))*(1+m*(a+b))) := by grind
  have matchP := factors m3 (by omega) (by omega) e
  rw [← matchP] at e
  have nz := Int.mul_ne_zero (show i-j≠0 by omega) (show a-c≠0 by omega)
  have both := Int.eq_of_mul_eq_mul_left nz e
  obtain ⟨sums,prod⟩ := factorSums m3 (by omega) (by omega) both
  have d : (j-k)*((i-j)-(a-b))=0 := by grind
  have f : (j-k)*((a+c)-(i+k))=0 := by grind
  have g := Int.mul_eq_zero.mp d
  have h := Int.mul_eq_zero.mp f
  omega


def inPalette (s m x : Int) := ∃ i, inRange s i ∧ label m i = x

theorem identity {s m x y z u v w A B C : Int} (big : large s m)
    (hx : inPalette s m x) (hy : inPalette s m y) (hz : inPalette s m z)
    (hu : inPalette s m u) (hv : inPalette s m v) (hw : inPalette s m w)
    (xy : x ≠ y) (yz : y ≠ z) (xz : x ≠ z)
    (na : A ≠ 0) (nb : B ≠ 0)
    (e : A*u = B*x+C) (f : A*v = B*y+C) (g : A*w = B*z+C) :
    B = A ∧ C = 0 := by
  have uw : u ≠ w := by
    intro eq
    apply xz
    apply Int.eq_of_mul_eq_mul_left nb
    grind
  have p : (x-y)*(u-w)=(x-z)*(u-v) := by
    apply Int.eq_of_mul_eq_mul_left na
    grind
  obtain ⟨i,hi,rfl⟩ := hx
  obtain ⟨j,hj,rfl⟩ := hy
  obtain ⟨k,hk,rfl⟩ := hz
  obtain ⟨a,ha,rfl⟩ := hu
  obtain ⟨b,hb,rfl⟩ := hv
  obtain ⟨c,hc,rfl⟩ := hw
  obtain ⟨rfl,rfl,rfl⟩ := triple big hi hj hk ha hb hc
    (by grind) (by grind) (by grind) p
  have ab : B = A := by
    apply Int.eq_of_mul_eq_mul_left (show label m i - label m j ≠ 0 by omega)
    grind
  exact ⟨ab,by grind⟩

def hit (S : List Int) (A B C y : Int) := S.any fun x => A*x == B*y+C

def contained (s m : Int) (S : List Int) := ∀ x ∈ S, inPalette s m x

theorem fewHits {s m A B C : Int} {S T : List Int}
    (big : large s m) (inputs : contained s m T) (outputs : contained s m S)
    (nd : T.Nodup) (na : A ≠ 0) (nb : B ≠ 0) (other : B ≠ A ∨ C ≠ 0) :
    (T.filter (hit S A B C)).length ≤ 2 := by
  generalize eq : T.filter (hit S A B C) = l
  have ok : ∀ y ∈ l, inPalette s m y ∧
      ∃ x, inPalette s m x ∧ A*x = B*y+C := by
    intro y hy
    rw [← eq] at hy
    obtain ⟨inside,yes⟩ := List.mem_filter.mp hy
    obtain ⟨x,member,hw⟩ := List.any_eq_true.mp yes
    exact ⟨inputs y inside,x,outputs x member,beq_iff_eq.mp hw⟩
  have unique : l.Nodup := by
    rw [← eq]
    exact nd.sublist List.filter_sublist
  match l with
  | [] | [_] | [_,_] => simp
  | x :: y :: z :: _ =>
    obtain ⟨hx,u,hu,e⟩ := ok x (by simp)
    obtain ⟨hy,v,hv,f⟩ := ok y (by simp)
    obtain ⟨hz,w,hw,g⟩ := ok z (by simp)
    simp only [List.nodup_cons,List.mem_cons] at unique
    have := identity big hx hy hz hu hv hw (by grind) (by grind) (by grind) na nb e f g
    omega


theorem oneSlope (T : List Int) (a b k : Int) (nz : a ≠ 0) (nd : T.Nodup) :
    (T.filter fun z => a*z+b == k).length ≤ 1 := by
  generalize eq : T.filter (fun z => a*z+b == k) = l
  have ok : ∀ z ∈ l, a*z+b = k := by
    intro z h
    rw [← eq] at h
    exact beq_iff_eq.mp (List.mem_filter.mp h).2
  have unique : l.Nodup := by
    rw [← eq]
    exact nd.sublist List.filter_sublist
  match l with
  | [] | [_] => simp
  | x :: y :: _ =>
    have p := ok x (by simp)
    have q := ok y (by simp)
    have := Int.eq_of_mul_eq_mul_left nz (show a*x=a*y by omega)
    simp [List.nodup_cons,this] at unique

def rowCount (X S : List Int) (A a b c d z : Int) :=
  (S.filter (hit X A (a*z+b) (c*z+d))).length

theorem sumBound {s m A a b c d : Int} {X S : List Int}
    (big : large s m) (hx : contained s m X) (hs : contained s m S) (nd : S.Nodup)
    (na : A ≠ 0) (T : List Int) :
    (T.map (rowCount X S A a b c d)).sum ≤
      2*T.length + (T.filter (fun z => a*z+b == 0)).length*S.length +
      (T.filter (fun z => a*z+b == A)).length*S.length := by
  induction T with
  | nil => simp
  | cons z t ih =>
    have coarse : rowCount X S A a b c d z ≤ S.length := List.length_filter_le _ _
    have fine (p : a*z+b ≠ 0) (q : a*z+b ≠ A) :
        rowCount X S A a b c d z ≤ 2 := fewHits big hs hx nd na p (Or.inl q)
    simp only [List.map_cons, List.sum_cons, List.length_cons, List.filter_cons,
      beq_iff_eq]
    split <;> split <;> try simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
    all_goals first | omega | (have := fine (by omega) (by omega); omega)

/-- For each (y,z), A*x is determined. At most 2|Y|+2|Z| pairs admit
any x in X. X and Y may use different parts of the same palette. -/
theorem bilinearBound {s m A a b c d : Int} {X Y Z : List Int}
    (big : large s m) (hx : contained s m X) (hy : contained s m Y)
    (ny : Y.Nodup) (nz : Z.Nodup)
    (lead : A ≠ 0) (mixed : a ≠ 0) :
    (Z.map (rowCount X Y A a b c d)).sum ≤ 2*Y.length+2*Z.length := by
  have p := sumBound (a:=a) (b:=b) (c:=c) (d:=d) big hx hy ny lead Z
  have h0 := Nat.mul_le_mul_right Y.length (oneSlope Z a b 0 mixed nz)
  have h1 := Nat.mul_le_mul_right Y.length (oneSlope Z a b A mixed nz)
  omega

theorem disjointBound {s m A B C : Int} {S T : List Int}
    (big : large s m) (inputs : contained s m T) (outputs : contained s m S)
    (nd : T.Nodup) (na : A ≠ 0) (nb : B ≠ 0)
    (disjoint : ∀ x ∈ T, x ∉ S) :
    (T.filter (hit S A B C)).length ≤ 2 := by
  by_cases ne : B ≠ A ∨ C ≠ 0
  · exact fewHits big inputs outputs nd na nb ne
  have empty : T.filter (hit S A B C) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro y hy
    obtain ⟨mem,yes⟩ := List.mem_filter.mp hy
    obtain ⟨x,hx,good⟩ := List.any_eq_true.mp yes
    have eq := beq_iff_eq.mp good
    have e : x=y := by
      apply Int.eq_of_mul_eq_mul_left na
      grind
    exact disjoint y mem (e ▸ hx)
  simp [empty]

end Palette

#print axioms Palette.largeBase
#print axioms Palette.productBound
#print axioms Palette.smallMultiple
#print axioms Palette.diff
#print axioms Palette.injective
#print axioms Palette.factors
#print axioms Palette.factorSums
#print axioms Palette.triple
#print axioms Palette.identity
#print axioms Palette.fewHits
#print axioms Palette.oneSlope
#print axioms Palette.sumBound
#print axioms Palette.bilinearBound
#print axioms Palette.disjointBound

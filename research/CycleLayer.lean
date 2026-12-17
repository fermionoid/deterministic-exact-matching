import CycleCore

/-!
The boundary bound for two directed balls. The first argument uses only
integer arithmetic. It replaces the square root telescope by a two-step
lower bound on growth under the hypothesis that all layers are expensive.
-/
namespace CycleCore

private theorem sq (x : Int) : 0 ≤ x*x := by
  by_cases h : 0≤x
  · exact Int.mul_nonneg h h
  · have := Int.mul_nonneg (show 0≤ -x by omega) (show 0≤ -x by omega)
    rwa [Int.neg_mul_neg] at this

private theorem grow (p x y z t : Int) (ht : t*t*p ≤ x)
    (hxy : x ≤ y) (hyz : y ≤ z) (large : 4*p*y < (y-x)*(z-y)) :
    (t+2)*(t+2)*p < z := by
  apply Classical.byContradiction
  intro h
  have a := Int.mul_le_mul_of_nonneg_right
    (show y-x ≤ y-t*t*p by omega) (show 0 ≤ z-y by omega)
  have b := Int.mul_le_mul_of_nonneg_left
    (show z-y ≤ (t+2)*(t+2)*p-y by omega) (show 0 ≤ y-t*t*p by omega)
  have identity : (y-t*t*p)*((t+2)*(t+2)*p-y) +
        (y-t*(t+2)*p)*(y-t*(t+2)*p) = 4*p*y := by grind
  have := sq (y-t*(t+2)*p)
  omega

/-- S i counts the first i layers, so S 0=0 and S 1 includes the root. -/
theorem thinLayer (r : Nat) (p : Int) (S : Nat → Int)
    (hr : 0<r) (hp : 0≤p) (h0 : S 0 = 0)
    (mono : ∀ i, S i ≤ S (i+1)) (small : 2*S (r+1) ≤ p) :
    ∃ i, i<r ∧
    (r:Int)*r*((S (i+1)-S i)*(S (i+2)-S (i+1))) ≤ 2*p*S (i+1) := by
  apply Classical.byContradiction
  intro no
  let K := 2*(r:Int)*r
  have kp : 0 < K := Int.mul_pos (Int.mul_pos (by decide) (by omega)) (by omega)
  have sh (i : Nat) (hi : i<r) :
      4*p*(K*S (i+1)) < (K*S (i+1)-K*S i)*(K*S (i+2)-K*S (i+1)) := by
    have a : 2*p*S (i+1) < (r:Int)*r*((S (i+1)-S i)*(S (i+2)-S (i+1))) :=
      Int.not_le.mp (fun le => no ⟨i,hi,le⟩)
    have b := Int.mul_lt_mul_of_pos_left a (Int.mul_pos (show (0:Int)<2 by decide) kp)
    have l : 2*K*(2*p*S (i+1)) = 4*p*(K*S (i+1)) := by grind
    have m : 2*K*((r:Int)*r*((S (i+1)-S i)*(S (i+2)-S (i+1)))) =
        (K*S (i+1)-K*S i)*(K*S (i+2)-K*S (i+1)) := by unfold K; grind
    rwa [l,m] at b
  have up (i : Nat) : K*S i ≤ K*S (i+1) :=
    Int.mul_le_mul_of_nonneg_left (mono i) (Int.le_of_lt kp)
  have go (j : Nat) (hj : j+1≤r) :
      ((j:Int)+1)*((j:Int)+1)*p < K*S (j+2) := by
    induction j using Nat.strongRecOn with
    | ind j ih =>
      have step := grow p (K*S j) (K*S (j+1)) (K*S (j+2))
      have a := up j
      have b := up (j+1)
      have c := sh j hj
      rcases j with _|j
      · have h := step 0 (by simp [h0]) a b c
        simp at h ⊢
        omega
      · rcases j with _|j
        · have h := step 0 (by have t := up 0; rw [h0,Int.mul_zero] at t; simpa using t) a b c
          simpa using h
        · have h := step ((j:Int)+1) (Int.le_of_lt (ih j (by omega) (by omega))) a b c
          rw [show ((j.succ.succ:Int)+1)=(j:Int)+1+2 by omega]
          exact h
  have final := go (r-1) (by omega)
  rw [show ((r-1:Nat):Int)+1=(r:Int) by omega,show r-1+2=r+1 by omega] at final
  have f := Int.mul_le_mul_of_nonneg_left small (sq r)
  have eq : (r:Int)*r*(2*S (r+1)) = K*S (r+1) := by unfold K; grind
  rw [eq] at f
  omega


noncomputable section
open Classical

variable {A V : Type}

def keep (xs : List A) (P : A → Prop) := xs.filter (fun x => decide (P x))
def bit (P : Prop) : Int := if P then 1 else 0
def number (xs : List A) (P : A → Prop) := total (fun x => bit (P x)) xs

theorem bitPos {p : Prop} (h : p) : bit p = 1 := by simp [bit,h]
theorem bitZero {p : Prop} (h : ¬p) : bit p = 0 := by simp [bit,h]
theorem bitRange (p : Prop) : 0≤bit p ∧ bit p≤1 := by unfold bit; split <;> omega

@[simp] theorem inKeep (x : A) (xs : List A) (P : A → Prop) :
    x ∈ keep xs P ↔ x ∈ xs ∧ P x := by simp [keep]

theorem totalMono (xs : List A) (f g : A → Int) (h : ∀ a ∈ xs, f a ≤ g a) :
    total f xs ≤ total g xs := by
  induction xs with
  | nil => simp
  | cons x t ih =>
    rw [push,push]
    exact Int.add_le_add (h x (by simp)) (ih fun a ha => h a (by simp [ha]))

theorem together (xs : List A) (f g : A → Int) :
    total (fun x => f x + g x) xs = total f xs + total g xs := by
  induction xs with
  | nil => simp
  | cons e t ih => rw [push,push,push,ih]; omega

theorem zeros (xs : List A) : total (fun _ => 0) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons e t ih => simp [ih]

theorem scale (xs : List A) (k : Int) (f : A → Int) :
    total (fun i => k*f i) xs = k*total f xs := by
  induction xs with
  | nil => simp
  | cons e t ih => rw [push,push,ih,Int.mul_add]

theorem switch (xs : List A) (ys : List V) (f : A → V → Int) :
    total (fun x => total (f x) ys) xs =
      total (fun y => total (fun x => f x y) xs) ys := by
  induction xs with
  | nil => simp [zeros]
  | cons e t ih => simp only [push,ih,together]

theorem numFilter (xs : List A) (P : A → Prop) (f : A → Int) :
    total f (keep xs P) = total (fun x => if P x then f x else 0) xs := by
  induction xs with
  | nil => rfl
  | cons e t ih =>
    unfold keep at *
    by_cases h : P e <;> simp [h,ih]

theorem keepLength (xs : List A) (P : A → Prop) :
    number xs P = ((keep xs P).length : Int) := by
  induction xs with
  | nil => rfl
  | cons e t ih =>
    unfold keep number at *
    by_cases h : P e <;> simp [h,bit] at * <;> omega

theorem numZero (xs : List A) (P : A → Prop) : 0 ≤ number xs P := by
  rw [keepLength]; omega

theorem numMono (xs : List A) {P Q : A → Prop} (imp : ∀ e ∈ xs, P e → Q e) :
    number xs P ≤ number xs Q := by
  apply totalMono
  intro e hem
  specialize imp e hem
  unfold bit
  split <;> split <;> grind

theorem numComplement (xs : List A) (P : A → Prop) :
    number xs P + number xs (fun x => ¬P x) = xs.length := by
  induction xs with
  | nil => rfl
  | cons e t ih =>
    unfold number at *
    by_cases h : P e <;> simp [h,bit] at * <;> omega

theorem numAdd (xs : List A) {P Q : A → Prop} (imp : ∀ e ∈ xs, P e → Q e) :
    number xs (fun x => Q x ∧ ¬P x) = number xs Q - number xs P := by
  induction xs with
  | nil => rfl
  | cons e t ih =>
    have h := ih fun x hx => imp x (by simp [hx])
    specialize imp e (by simp)
    unfold number at *
    simp only [push]
    by_cases p : P e
    · simp [bit,p,imp p] at *; omega
    · by_cases q : Q e <;> simp [bit,p,q] at * <;> omega

theorem numPair (xs : List A) (P Q : A → Prop)
    (dis : ∀ x ∈ xs, P x → Q x → False) :
    number xs P + number xs Q ≤ xs.length := by
  have h : number xs Q ≤ number xs (fun x => ¬P x) :=
    numMono xs fun x hx q p => dis x hx p q
  have := numComplement xs P
  omega

theorem hasOne (xs : List A) {P : A → Prop} {e : A} (he : e ∈ xs) (hp : P e) :
    1 ≤ number xs P := by
  rw [keepLength]
  have a := List.length_pos_of_mem (show e ∈ keep xs P by simp [he,hp])
  omega

theorem thinByImage (xs : List A) (ys : List V) (f : A → V) (P : V → Prop)
    (S : A → Prop) (cap : Int) (inc : ∀ e ∈ xs, f e ∈ ys)
    (cnt : ∀ v, number xs (fun x => S x ∧ f x = v) ≤ cap) :
    number xs (fun x => S x ∧ P (f x)) ≤ cap * number ys P := by
  let d := fun x y => bit ((S x ∧ f x=y) ∧ P y)
  apply Int.le_trans (b:=total (fun x => total (d x) ys) xs)
  · apply totalMono
    intro x hx
    by_cases h : S x ∧ P (f x)
    · rw [bitPos h]
      exact hasOne ys (P:=fun y => (S x ∧ f x=y) ∧ P y) (inc x hx) ⟨⟨h.1,rfl⟩,h.2⟩
    · rw [bitZero h]
      exact positive _ (fun y => (bitRange _).1) _
  · rw [switch xs ys d]
    unfold number
    rw [← scale]
    apply totalMono
    intro y _
    by_cases py : P y
    · specialize cnt y
      unfold number at cnt
      simpa only [d,py,and_true,bitPos True.intro,Int.mul_one] using cnt
    · simp [d,py,bit,zeros]


namespace Net

variable (G : Net V A)

/-- Multiplicity counts physical positions, using their supplied indices. -/
def Multiplicity (es : List A) (mu : Int) :=
  ∀ u v, number es (fun e => G.src e=u ∧ G.dst e=v) ≤ mu

def Inside (vs : List V) (es : List A) :=
  ∀ e ∈ es, G.src e ∈ vs ∧ G.dst e ∈ vs

theorem rectangle (vs : List V) (es : List A) (mu : Int)
    (sparse : G.Multiplicity es mu) (endpts : G.Inside vs es)
    (P Q : V → Prop) :
    number es (fun e => P (G.src e) ∧ Q (G.dst e)) ≤
      mu * number vs P * number vs Q := by
  apply thinByImage es vs G.dst Q (fun e => P (G.src e))
    (mu*number vs P) (fun e h => (endpts e h).2)
  intro y
  apply Int.le_trans (b:= number es (fun e => G.dst e=y ∧ P (G.src e)))
    (numMono _ fun _ _ h => And.intro h.2 h.1)
  apply thinByImage es vs G.src P (fun e => G.dst e=y)
    mu (fun e h => (endpts e h).1)
  intro x
  exact Int.le_trans (numMono _ fun _ _ h => And.intro h.2 h.1) (sparse x y)

def Across (P : V → Prop) (e : A) := P (G.src e) ∧ ¬P (G.dst e)

def Cheap (vs : List V) (es : List A) (r : Nat) (mu : Int) (P : V → Prop) :=
  let n := (vs.length:Int)
  let x := number vs P
  let y := number vs (fun v => ¬P v)
  0 < x ∧ 0 < y ∧
  (r:Int)*r*number es (G.Across P) ≤ 2*mu*(n*n-x*x-y*y)

def Within (es : List A) (x y : V) (l : Nat) :=
  ∃ p, G.Walk x p y ∧ (∀ e ∈ p, e ∈ es) ∧ p.length ≤ l

theorem concat {es : List A} {u v w : V} {i j : Nat}
    (a : G.Within es u v i) (b : G.Within es v w j) :
    G.Within es u w (i+j) := by
  obtain ⟨p,x,pa,hp⟩ := a
  obtain ⟨q,y,qb,hq⟩ := b
  refine ⟨p++q,G.join x y,?_,by rw [List.length_append]; omega⟩
  intro e hem
  exact (List.mem_append.mp hem).elim (pa e) (qb e)

def Ball (es : List A) (b : Bool) (u : V) (j : Nat) (x : V) :=
  if b then G.Within es x u j else G.Within es u x j

def radiusCount (vs : List V) (es : List A) (b : Bool) (u : V) : Nat → Int
  | 0 => 0
  | i+1 => number vs (G.Ball es b u i)

theorem ballMono (es : List A) (b : Bool) (u x : V) (j : Nat)
    (h : G.Ball es b u j x) : G.Ball es b u (j+1) x := by
  cases b <;> simp only [Ball,Bool.false_eq_true,ite_false,ite_true] at h ⊢ <;>
    obtain ⟨p,xp,mem,le⟩ := h <;> exact ⟨p,xp,mem,by omega⟩

theorem ballStep {es : List A} (b : Bool) (u : V) (j : Nat) {e : A} (he : e∈es) :
    G.Ball es b u j (if b then G.dst e else G.src e) →
      G.Ball es b u (j+1) (if b then G.src e else G.dst e) := by
  have a : G.Within es (G.src e) (G.dst e) 1 :=
    ⟨[e],.cons e (.nil _),by intro z hz; simp at hz; rwa [hz],by simp⟩
  cases b with
  | false =>
    simp only [Ball,Bool.false_eq_true,ite_false]
    exact fun h => G.concat h a
  | true =>
    simp only [Ball,ite_true]
    exact fun h => by simpa [Nat.add_comm] using G.concat a h

def band (es : List A) (b : Bool) (u : V) (j : Nat) (x : V) :=
  G.Ball es b u j x ∧ (∀ i, j=i+1 → ¬G.Ball es b u i x)

theorem bandSize (vs : List V) (es : List A) (b : Bool) (u : V) (j : Nat) :
    number vs (G.band es b u j) =
    G.radiusCount vs es b u (j+1) - G.radiusCount vs es b u j := by
  cases j with
  | zero =>
    have eq : G.band es b u 0 = G.Ball es b u 0 := by
      funext x
      simp [band]
    simp only [eq,radiusCount,Int.sub_zero]
  | succ j =>
    have eq : G.band es b u (j+1) =
        (fun x => G.Ball es b u (j+1) x ∧ ¬G.Ball es b u j x) := by
      funext x
      apply propext
      refine ⟨fun h => ⟨h.1,h.2 j rfl⟩,?_⟩
      exact fun h => ⟨h.1,fun i he => by obtain rfl := Nat.succ.inj he; exact h.2⟩
    rw [eq]
    exact numAdd vs (P:=G.Ball es b u j) (Q:=G.Ball es b u (j+1))
      (fun x _ => G.ballMono es b u x j)

theorem adjacent {es : List A} (b : Bool) (u : V) (j : Nat)
    {e : A} (he : e∈es)
    (inside : G.Ball es b u j (if b then G.dst e else G.src e))
    (outside : ¬G.Ball es b u j (if b then G.src e else G.dst e)) :
    G.band es b u j (if b then G.dst e else G.src e) ∧
    G.band es b u (j+1) (if b then G.src e else G.dst e) := by
  refine ⟨⟨inside,?_⟩,⟨G.ballStep b u j he inside,?_⟩⟩
  · intro k hk hit
    exact outside (by rw [hk]; exact G.ballStep b u k he hit)
  · intro k hk
    obtain rfl := Nat.succ.inj hk
    exact outside


private theorem price (r mu p x y a b e : Int) (hm : 0≤mu) (hx : 0 < x)
    (hxy : x+y=p) (hs : 2*x≤p) (count : e ≤ mu*a*b)
    (charge : r*r*(a*b)≤2*p*x) : r*r*e ≤ 2*mu*(p*p-x*x-y*y) := by
  have f := Int.mul_le_mul_of_nonneg_left count (sq r)
  have g := Int.mul_le_mul_of_nonneg_left charge hm
  have eq : r*r*(mu*a*b) = mu*(r*r*(a*b)) := by grind
  have sign := Int.mul_nonneg hm
    (Int.mul_nonneg (Int.le_of_lt hx) (show 0≤y-x by omega))
  have rest : 2*mu*(p*p-x*x-y*y) = mu*(2*p*x) + 2*(mu*(x*(y-x))) := by
    rw [← hxy]
    grind
  rw [eq] at f
  omega

theorem smallSide (vs : List V) (es : List A) (r : Nat) (mu : Int)
    (hr : 0<r) (hm : 0≤mu) (sparse : G.Multiplicity es mu)
    (endpts : G.Inside vs es) (b : Bool) (u : V) (root : u ∈ vs)
    (small : 2*number vs (G.Ball es b u r) ≤ vs.length) :
    ∃ P, G.Cheap vs es r mu P := by
  let S := G.radiusCount vs es b u
  have mono (i : Nat) : S i ≤ S (i+1) := by
    cases i with
    | zero => exact numZero _ _
    | succ j =>
      exact numMono _ (P:=G.Ball es b u j) (Q:=G.Ball es b u (j+1))
        fun x _ => G.ballMono es b u x j
  obtain ⟨j,hj,cut⟩ := thinLayer r vs.length S hr (by omega) rfl mono small
  let F := G.Ball es b u j
  let H := fun x => ¬F x
  let A0 := G.band es b u j
  let A1 := G.band es b u (j+1)
  have one : F u := by
    have a : G.Within es u u j := ⟨[],.nil _,by simp,by simp⟩
    simp [F,Ball,a]
  have lo := hasOne vs root one
  have add : number vs F + number vs H = vs.length := numComplement vs F
  have le (k : Nat) (h : j ≤ k) : number vs F ≤ S (k+1) := by
    induction k with
    | zero =>
      have z : j=0 := by omega
      subst j
      exact Int.le_refl _
    | succ k ih =>
      by_cases eq : j=k+1
      · subst j; exact Int.le_refl _
      · exact Int.le_trans (ih (by omega)) (mono _)
  have half : 2*number vs F ≤ vs.length :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_left (le r (by omega)) (by decide)) small
  have thin : (r:Int)*r*(number vs A0 * number vs A1) ≤ 2*(vs.length:Int)*number vs F := by
    unfold A0 A1
    rw [bandSize,bandSize]
    exact cut
  cases b with
  | false =>
    have cross : number es (G.Across F) ≤ mu * number vs A0 * number vs A1 := by
      apply Int.le_trans _ (G.rectangle vs es mu sparse endpts A0 A1)
      apply numMono
      intro e he e1
      exact G.adjacent false u j he e1.1 e1.2
    exact ⟨F,lo,by change 0 < number vs H; omega,price _ _ _ _ _ _ _ _ hm lo add half cross thin⟩
  | true =>
    have cross : number es (G.Across H) ≤ mu * number vs A0 * number vs A1 := by
      rw [Int.mul_assoc,Int.mul_comm (number vs A0),← Int.mul_assoc]
      apply Int.le_trans _ (G.rectangle vs es mu sparse endpts A1 A0)
      apply numMono
      intro e he e1
      have c := G.adjacent true u j he (Classical.byContradiction e1.2) e1.1
      exact ⟨c.2,c.1⟩
    have aux := price _ _ _ _ _ _ _ _ hm lo add half cross thin
    have back : (fun x => ¬H x) = F := by funext x; simp [H]
    refine ⟨H,?_⟩
    unfold Cheap
    dsimp only
    rw [back]
    have comm : (vs.length:Int)*vs.length - number vs H * number vs H - number vs F * number vs F =
        (vs.length:Int)*vs.length - number vs F * number vs F - number vs H * number vs H := by omega
    rw [comm]
    exact ⟨by omega,lo,aux⟩

/-- If no ordered pair is far, the diameter promise holds. Otherwise
one of the two directed balls yields a cut with a squared-size budget. -/
theorem cutOrShort (vs : List V) (es : List A) (r : Nat) (mu : Int)
    (hr : 0<r) (hm : 0≤mu) (sparse : G.Multiplicity es mu)
    (endpts : G.Inside vs es) :
    (∃ P, G.Cheap vs es r mu P) ∨
    ∀ u ∈ vs, ∀ v ∈ vs, G.Within es u v (r+r) := by
  apply Classical.or_iff_not_imp_left.mpr
  intro no u hu v hv
  apply Classical.byContradiction
  intro far
  have h := numPair vs (G.Ball es false u r) (G.Ball es true v r) (by
    intro w _ p q
    apply far
    exact G.concat (i:=r) (j:=r) (v:=w) p q)
  by_cases a : 2*number vs (G.Ball es false u r) ≤ vs.length
  · exact no (G.smallSide vs es r mu hr hm sparse endpts false u hu a)
  · exact no (G.smallSide vs es r mu hr hm sparse endpts true v hv (by omega))

end Net
end
end CycleCore

#print axioms CycleCore.thinLayer
#print axioms CycleCore.thinByImage
#print axioms CycleCore.Net.rectangle
#print axioms CycleCore.Net.bandSize
#print axioms CycleCore.Net.smallSide
#print axioms CycleCore.Net.cutOrShort

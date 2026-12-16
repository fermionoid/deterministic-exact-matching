import Recovery.Weight

/-! A bound by averaging over all starts of an alternating segment.
All scores count incidences. The bound allows either color to be minimized. -/
namespace Recovery
open Separator CliqueCompletion
noncomputable section
open Classical
variable {V : Type}

def series (g : V → V) (w : V → Nat) : Nat → V → Nat
  | 0,_ => 0
  | k+1,v => w v + series g w k (g v)

theorem sumSeries (G : Graph V) {b f : V → V} (hb : Inv b) (hf : Inv f)
    (w : V → Nat) (k : Nat) :
    total G.vs (series (fun i => b (f i)) w k) = k * total G.vs w := by
  induction k with
  | zero =>
    have z : series (fun i=> b (f i)) w 0 = fun _ => 0 := by funext i; rfl
    simp [z]
  | succ k ih =>
    let g := fun i => b (f i)
    have eq : series g w (k+1) = fun v => w v + series g w k (b (f v)) := by
      funext v; rfl
    rw [eq,addTotal,invTotal G hf (fun i=>series g w k (b i)),invTotal G hb (series g w k)]
    rw [Nat.succ_mul]
    change total G.vs w + total G.vs (series (fun i => b (f i)) w k) = _
    rw [ih]; omega

structure State (G : Graph V) (b f p : V → V) (x : V) : Prop where
  legal : Legal G p
  other : ∃ y, Pair p x y
  choices : ∀ i, p i = i ∨ p i = b i ∨ p i = f i

def potential (G : Graph V) (c : Color V) (b p : V → V) (v : V) :=
  score G c p + 2 * atVertex c b v

variable [DecidableEq V]

def LocalMin (G : Graph V) (c : Color V) (b : V → V) (q : Nat) :=
  ∀ p, Legal G p → Full p → cost G b p ≤ 2*q → score G c b ≤ score G c p

def Quick (G : Graph V) (R : Nat) :=
  ∀ p, Legal G p → ∀ x y, Pair p x y →
    ∃ k, Legal G k ∧ Full k ∧ cost G p k ≤ 2*R

theorem initial {G : Graph V} {b : V → V} (hb : Legal G b) (full : Full b)
    (c : Color V) (f : V → V) (x : V) :
    State G b f (cut b x) x ∧ cost G b (cut b x) = 0 ∧
      potential G c b (cut b x) x = score G c b := by
  refine ⟨⟨cutLegal hb x,⟨b x,Ne.symm (full x),?_⟩,?_⟩,cutFree _ _ _,
          deleteScore G c hb.1 (full x)⟩
  · intro i
    have := full i
    unfold cut; grind
  · intro i; unfold cut; grind

/-- Follow the edge prescribed by f from the current hole. When the cycle
closes, charge its cost and reset to the reference with one edge removed. -/
theorem advance {G : Graph V} {b f p : V → V} {x : V} {q : Nat} {c : Color V}
    (hb : Legal G b) (bf : Full b) (hf : Legal G f) (ff : Full f)
    (opt : LocalMin G c b q) (S : State G b f p x) (room : cost G b p + 2 ≤ 2*q) :
    ∃ p', State G b f p' (b (f x)) ∧ cost G b p' ≤ cost G b p + 2 ∧
      potential G c b p' (b (f x)) + 2*atVertex c b x ≤
      potential G c b p x + 2*atVertex c f x := by
  obtain ⟨hp,⟨y,xy,fix⟩,uses⟩ := S
  have px := (fix x).mpr (.inl rfl)
  have py := (fix y).mpr (.inr rfl)
  have edge := (hf.2 x).resolve_left (ff x)
  have xe := Ne.symm (ff x)
  by_cases done : f x = y
  · have e : G.edge x y := done ▸ edge
    have cp := addCost G hb.1 xy px py
    have cc := addScore G c xy px py
    have legal := joinLegal hp xy px py e
    have all : Full (join p x y) := by
      intro i; unfold join; grind
    have ge := opt _ legal all (Nat.le_trans cp room)
    obtain ⟨s,z,v⟩ := initial hb bf c f (b (f x))
    refine ⟨_,s,by omega,?_⟩
    rw [v]
    unfold potential atVertex
    rw [done]; omega
  have pinv := hp.1
  have finv := hf.1
  have binv := hb.1
  unfold CliqueCompletion.Inv at pinv finv binv
  have mz : p (f x) = b (f x) := by
    specialize uses (f x)
    grind
  have nx := bf (f x)
  have busy : p (f x) ≠ f x := mz.symm ▸ nx
  let h := cut p (f x)
  have free1 : h x=x := by unfold h cut; grind
  have free2 : h (f x)=f x := by simp [h,cut]
  let g := join h x (f x)
  have lg : Legal G g := joinLegal (cutLegal hp _) xe free1 free2 edge
  have cp := deleteCost G hb.1 hp.1 busy
  have cp' := addCost G hb.1 xe free1 free2
  have dec := deleteScore G c hp.1 busy
  have add := addScore G c xe free1 free2
  refine ⟨g,⟨lg,⟨y,?_,?_⟩,?_⟩,?_,?_⟩
  · grind
  · intro i
    unfold g join h cut
    grind
  · intro i
    specialize uses i
    unfold g join h cut
    grind
  · change cost G b h ≤ _ at cp
    exact Nat.le_trans cp' (Nat.add_le_add_right cp _)
  · have same : atVertex c p (f x) = atVertex c b (b (f x)) := by
      unfold atVertex
      rw [mz,binv,c.sym]
    rw [same] at dec
    change score G c h + _ = _ at dec
    change score G c g = _ at add
    change score G c g = score G c h + 2*atVertex c f x at add
    unfold potential
    omega


theorem accumulate {G : Graph V} {b f : V → V} {q R : Nat} {c : Color V}
    (hb : Legal G b) (bf : Full b) (hf : Legal G f) (ff : Full f)
    (opt : LocalMin G c b q) (fast : Quick G R)
    (k : Nat) (x : V) (p : V → V) (S : State G b f p x)
    (room : cost G b p + 2*k + 2*R ≤ 2*q) :
    score G c b + 2 * series (fun i => b (f i)) (atVertex c b) k x ≤
      potential G c b p x + 2 * series (fun i => b (f i)) (atVertex c f) k x + 2*R := by
  induction k generalizing p x with
  | zero =>
    obtain ⟨y,holes⟩ := S.other
    obtain ⟨m,legal,full,cp⟩ := fast p S.legal x y holes
    have c1 := subadditive G b p m
    have c2 := repairBound G c p m
    have h := opt m legal full (by omega)
    simp only [series,potential]
    omega
  | succ k ih =>
    obtain ⟨p',S',cp,w⟩ := advance hb bf hf ff opt S (by omega)
    have := ih (b (f x)) p' S' (by omega)
    rw [series,series]; omega

/-- Averaging over all starting vertices. The cost in this statement
counts incidences and hence is twice the number of red edges. -/
theorem suffixGap {G : Graph V} {b f : V → V} {q R k : Nat} {c : Color V}
    (hb : Legal G b) (bf : Full b) (hf : Legal G f) (ff : Full f)
    (opt : LocalMin G c b q) (fast : Quick G R) (room : k + R ≤ q) :
    k * score G c b ≤ k * score G c f + G.vs.length * R := by
  have h (x : V) : series (fun i => b (f i)) (atVertex c b) k x ≤
      series (fun i => b (f i)) (atVertex c f) k x + R := by
    obtain ⟨s,z,eq⟩ := initial hb bf c f x
    have g := accumulate hb bf hf ff opt fast k x (cut b x) s (by omega)
    omega
  have y : total G.vs (series (fun i => b (f i)) (atVertex c b) k) ≤
           total G.vs (fun i => series (fun i => b (f i)) (atVertex c f) k i + R) :=
    lessTotal (fun i _ => h i)
  rw [addTotal,constTotal,sumSeries G hb.1 hf.1,sumSeries G hb.1 hf.1] at y
  exact y

end
end Recovery

import Recovery.Suffix
import Recovery.Balance
import Separator.Odd

/-! Combining changes on disjoint sets of vertices. -/
namespace Recovery
open CliqueCompletion Separator
noncomputable section
open Classical
variable {V : Type}

abbrev PM (G : Graph V) (p : V → V) := Legal G p ∧ Full p

structure Order (V : Type) where
  row : V → Nat
  unique : ∀ i j, row i = row j → i = j
  priority : V → V → Nat

def Improves (o : Order V) (b f : V → V) (x : V) :=
  o.priority x (f x) < o.priority x (b x) ∧
  ∀ y, o.row y < o.row x → f y = b y

def Early (o : Order V) (b f : V → V) (j : Nat) :=
  ∃ x, o.row x < j ∧ Improves o b f x

def Late (o : Order V) (b f : V → V) (j : Nat) :=
  ∀ i, o.row i < j → f i = b i

def First (G : Graph V) (o : Order V) (c : Color V) (b : V → V) :=
  ∀ f, PM G f → score G c f = score G c b → ∀ x, ¬Improves o b f x

def diff (b f : V → V) (x : V) := f x ≠ b x

def Within (b f : V → V) (S : V → Prop) := ∀ i, diff b f i → S i

def Agrees (b f : V → V) (S : V → Prop) := ∀ i, S i → f i = b i

def Short (G : Graph V) (b f : V → V) (p : Nat) :=
  size G (diff b f) ≤ 2*p

structure Signed (c s : Color V) : Prop where
  sign : s=c ∨ s=opposite c

def gain (G : Graph V) (c : Color V) (b f : V → V) (v : Nat) :=
  score G c f = score G c b + 2*v

theorem signedEq {G : Graph V} {c s : Color V} {p b : V → V}
    (sign : Signed c s) (pp : Full p) (bb : Full b) (eq : score G s p = score G s b) :
    score G c p = score G c b := by
  rcases sign.sign with h|h
  · rwa [←h]
  · rw [h] at eq
    have := oppositeScore G c pp
    have := oppositeScore G c bb
    omega

theorem scoreEven {G : Graph V} (c : Color V) {p : V → V} (hp : Legal G p) :
    EvenNat (score G c p) := by
  let C := fun i => c.w i (p i) = 1
  have eq : score G c p = size G C := by
    apply changeTotal
    intro i _
    have := c.unit i (p i)
    by_cases e : C i
    · rw [yes e]; exact e
    · rw [no e]
      unfold C at e
      unfold atVertex
      omega
  rw [eq]
  apply pairedEven G p hp.1
  intro i hi
  unfold C at *
  have : p i ≠ i := by
    intro eq
    rw [eq,c.zero] at hi
    omega
  exact ⟨this,by rw [hp.1 i,c.sym]; exact hi⟩

theorem gainBound {G : Graph V} {p n : Nat} {c : Color V} {b f : V → V}
    (short : Short G b f p)
    (lt : score G c b < score G c f) (eq : gain G c b f n) : 0 < n ∧ n ≤ p := by
  have upper : score G c f ≤ score G c b + size G (diff b f) := by
    unfold score size mass
    rw [←addTotal]; apply lessTotal
    intro i _
    by_cases h : diff b f i
    · rw [yes h]
      have := c.unit i (f i)
      unfold atVertex
      omega
    · unfold diff at h
      have h' : f i=b i := by grind
      simp [atVertex,h']
  unfold gain at eq
  unfold Short at short
  omega

theorem existsGain {G : Graph V} {p : Nat} {c : Color V} {b f : V → V}
    (hb : PM G b) (hf : PM G f) (short : Short G b f p)
    (lt : score G c b < score G c f) :
    ∃ n, 0 < n ∧ n ≤ p ∧ gain G c b f n := by
  obtain ⟨x,eb⟩ := scoreEven c hb.1
  obtain ⟨y,ef⟩ := scoreEven c hf.1
  have g : gain G c b f (y-x) := by unfold gain; omega
  have := gainBound short lt g
  exact ⟨_,this.1,this.2,g⟩

theorem stableDiff {b f : V → V} (hb : Inv b) (hf : Inv f) :
    Stable (diff b f) b ∧ Stable (diff b f) f := by
  unfold Stable diff
  unfold CliqueCompletion.Inv at *
  grind

def combine (b f g : V → V) := pick (diff b f) g f

theorem compLeft (b f g : V → V) {i : V} (hi : diff b f i) :
    combine b f g i = f i := pick_yes hi g f

theorem compRight (b f g : V → V) {i : V} (hi : f i = b i) :
    combine b f g i = g i := pick_no (s:=diff b f) (fun h => h hi) g f

theorem compOk {G : Graph V} {b f g : V → V} (hb : PM G b) (hf : PM G f)
    (hg : PM G g) (dis : ∀ i, diff b f i → g i=b i) : PM G (combine b f g) := by
  obtain ⟨st,ft⟩ := stableDiff hb.1.1 hf.1.1
  have gt : Stable (diff b f) g := by
    have a (i : V) (d : diff b f i) : diff b f (g i) := (dis i d) ▸ ((st i).mpr d)
    intro i
    exact ⟨fun d => by simpa only [hg.1.1 i] using a (g i) d,a i⟩
  refine ⟨(pick_ok hg.1 hf.1 gt ft).1,?_⟩
  intro i
  by_cases h : diff b f i
  · rw [compLeft _ _ _ h]; exact hf.2 _
  · rw [compRight _ _ _ (by unfold diff at h; grind)]; exact hg.2 _

theorem compScores (G : Graph V) (c : Color V) {b f g : V → V}
    (dis : ∀ i, diff b f i → g i=b i) :
    score G c (combine b f g) + score G c b = score G c f + score G c g := by
  unfold score
  rw [←addTotal,←addTotal]
  apply changeTotal
  intro i _
  unfold atVertex
  by_cases h : diff b f i
  · rw [compLeft _ _ _ h,dis i h]
  · have e : f i=b i := Classical.byContradiction h
    rw [compRight _ _ _ e,e,Nat.add_comm]

theorem compWithin {b f g : V → V} {A B : V → Prop}
    (fa : Within b f A) (gb : Within b g B) :
    Within b (combine b f g) (fun i => A i ∨ B i) := by
  intro i h
  by_cases d : diff b f i
  · exact .inl (fa i d)
  · have e : f i=b i := Classical.byContradiction d
    exact .inr (gb i (by unfold diff at *; rwa [compRight _ _ _ e] at h))

theorem compEarly {o : Order V} {b f g : V → V} {j : Nat}
    (first : Early o b f j) (other : Late o b g j ∨ Early o b g j) :
    Early o b (combine b f g) j := by
  obtain ⟨x,hx,lt,prev⟩ := first
  have d : diff b f x := by unfold diff; grind
  have lead (u : ∀ i, o.row i < o.row x → g i=b i) :
      Early o b (combine b f g) j := by
    refine ⟨x,hx,⟨?_,?_⟩⟩
    · rw [compLeft _ _ _ d]; exact lt
    · intro i hi; rw [compRight _ _ _ (prev i hi),u i hi]
  rcases other with h|⟨y,hy,lt',prev'⟩
  · exact lead (fun i hi => h i (by omega))
  by_cases c : o.row x ≤ o.row y
  · exact lead (fun i hi => prev' i (by omega))
  refine ⟨y,hy,⟨?_,?_⟩⟩
  · rw [compRight _ _ _ (prev y (by omega))]
    exact lt'
  · intro i hi; rw [compRight _ _ _ (prev i (by omega)),prev' i hi]

end
end Recovery

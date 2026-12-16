import Recovery.Rounding

/-! Add one optimum witnessing each pair of prescribed edges. Odd cuts
crossed more than once by the reference then have positive slack. -/
namespace Recovery
open CliqueCompletion Separator
noncomputable section
open Classical
variable {V : Type} {G : Graph V} {D A B S T : V → Prop}
  {x y c : V → V → Nat} {p : V → V} {k r : Nat}

variable {L : List (V → V)} {b : V → V}

def whole (_ : V) := True
def incidence (p : V → V) := mark whole p

def pool (L : List (V → V)) (i j : V) := total L (fun p=>incidence p i j)

def Touches (L : List (V → V)) (b : V → V) :=
  ∀ i j, ∃ f, f ∈ L ∧ f i=b i ∧ f j=b j

theorem makeList (G : Graph V) (b : V → V) (P : (V → V) → Prop) (has : ∃ p, P p)
    (both : ∀ i j, ∃ p, P p ∧ p i=b i ∧ p j=b j) :
    ∃ L, 0 < List.length L ∧ (∀ p, p ∈ L → P p) ∧ Touches L b := by
  obtain ⟨p0,pok⟩ := has
  let q := fun i j=> (both i j).choose
  have use (i j : V) : P (q i j) ∧ q i j i=b i ∧ q i j j=b j := (both i j).choose_spec
  let L := p0 :: G.vs.flatMap (fun i=>G.vs.map (q i))
  refine ⟨L,by simp [L],?_,?_⟩
  · intro p h
    rcases List.mem_cons.mp h with h|h
    · rwa [h]
    obtain ⟨i,_,m⟩ := List.mem_flatMap.mp h
    obtain ⟨j,_,e⟩ := List.mem_map.mp m
    rw [←e]; exact (use i j).1
  · intro i j
    exact ⟨q i j,List.mem_cons.mpr (.inr (List.mem_flatMap.mpr
      ⟨i,G.full i,List.mem_map.mpr ⟨j,G.full j,rfl⟩⟩)),(use i j).2⟩

theorem poolFrame (legal : ∀ p, p ∈ L → PM G p) :
    Frame G whole L.length (pool L) := by
  have frames (p : V → V) (hp : p ∈ L) : Frame G whole 1 (incidence p) :=
    markFrame G (by intro; rfl) (legal p hp).1.1 (fun i _=>(legal p hp).2 i)
  constructor
  · intro i j
    exact changeTotal (fun p hp=>(frames p hp).sym i j)
  · intro i
    have e : pool L i i = total L (fun _=>0) :=
      changeTotal (fun p hp=>(frames p hp).diag i)
    rw [e]; simp
  · exact fun _ _ _=>trivial
  · intro i _
    have h : selected G whole (pool L i) = total G.vs (fun j=>total L
        (fun p=>incidence p i j)) := by simp [selected,whole,pool]
    rw [h,swapTotal G.vs L (fun j p=>incidence p i j)]
    have val : total L (fun p=>total G.vs (incidence p i))=total L (fun _=>1) := by
      apply changeTotal
      intro p hp
      exact (selAll G whole _ (by simp [whole])).symm.trans ((frames p hp).reg i trivial)
    rw [val]; simp

theorem poolCut (G : Graph V) (L : List (V → V)) (S : V → Prop) :
    across G (pool L) S = total L (fun p=>across G (incidence p) S) := by
  induction L with
  | nil => simp [pool,across,selected]
  | cons p L ih =>
    have h : pool (p::L) = fun i j=> incidence p i j + pool L i j := by
      funext i j; simp [pool]
    rw [h,consTotal,←ih]
    simp only [across,selectedAdd]

theorem poolCost (G : Graph V) (L : List (V → V)) (s : Color V) :
    dotOn G whole whole (pool L) s.w = total L (score G s) := by
  induction L with
  | nil => simp [pool,dotOn,selected]
  | cons p L ih =>
    have h : pool (p::L) = fun i j=> incidence p i j + pool L i j := by
      funext i j; simp [pool]
    have val : dotOn G whole whole (incidence p) s.w = score G s p := by
      rw [incidence,markCost G (by intro i; rfl : Stable whole p)]
      exact selAll G whole _ (by simp [whole])
    rw [h,consTotal,←ih,←val]
    simp only [dotOn,Nat.add_mul,selectedAdd]

theorem poolUsed {i j : V} (g : 0 < pool L i j) :
    ∃ p, p ∈ L ∧ p i=j := by
  apply Classical.byContradiction
  intro none
  have e : pool L i j = total L (fun _=>0) := by
    apply changeTotal
    intro p hp
    exact markNo (fun eq=>none ⟨p,hp,eq.symm⟩)
  simp [e] at g

theorem pairGap (G : Graph V) {A : V → Prop} (many : 1 < size G A) :
    ∃ i j, A i ∧ A j ∧ i≠j := by
  obtain ⟨i,ai⟩ := nonempty many
  apply Classical.byContradiction
  intro none
  have le : size G A ≤ size G (fun j=>j=i) := by
    apply subSize
    intro j aj
    exact Classical.byContradiction (fun ne=>none ⟨j,i,aj,ai,ne⟩)
  rw [singleton] at le
  omega

theorem poolSlack (G : Graph V) (touch : Touches L b)
    (many : 1 < across G (incidence b) S) :
    ∃ p, p ∈ L ∧ 1 < across G (incidence p) S := by
  have sub : Inside S whole := fun _ _=>trivial
  rw [incidence,markCount G sub] at many
  obtain ⟨i,j,ai,aj,ne⟩ := pairGap G many
  obtain ⟨p,hp,qi,qj⟩ := touch i j
  refine ⟨p,hp,?_⟩
  rw [incidence,markCount G sub]
  have h : size G (fun v=>v=i ∨ v=j) ≤ size G (fun v=>S v ∧ ¬S (p v)) := by
    apply subSize
    rintro v (rfl|rfl)
    · rwa [qi]
    · rwa [qj]
  rw [countTwo ne] at h
  exact h

theorem totalExtra {W : Type} {l : List W} {g : W → Nat}
    (le : ∀ i, i ∈ l → 1 ≤ g i) (more : ∃ i, i ∈ l ∧ 1 < g i) :
    l.length < total l g := by
  induction l with
  | nil => simp at more
  | cons i l ih =>
    have e := le i (by simp)
    have u (v : W) (h : v ∈ l) := le v (by simp [h])
    rw [consTotal,List.length_cons]
    obtain ⟨v,hv,h⟩ := more
    rcases List.mem_cons.mp hv with h1|h1
    · have b : total l (fun _=>1) ≤ total l g := lessTotal u
      rw [constTotal,Nat.mul_one] at b
      subst v; omega
    · have := ih u ⟨v,h1,h⟩
      omega

theorem poolScale (legal : ∀ p, p ∈ L → PM G p) (touch : Touches L b) :
    FitsScale G whole (pool L) b L.length (G.vs.length+1) 1 := by
  constructor
  · intro i _
    obtain ⟨p,hp,h,_⟩ := touch i i
    have u := totalTerm (fun f=>incidence f i (b i)) hp
    change incidence p i (b i) ≤ pool L i (b i) at u
    rw [←h,incidence,markYes (D:=whole) trivial] at u
    rw [←h]
    exact Nat.mul_pos (by omega) u
  · intro S sub odd
    have lo (p : V → V) (hp : p ∈ L) : 1 ≤ across G (incidence p) S :=
      markPositive G sub (legal p hp).1.1 (fun _ _=>(legal p hp).2 _) odd
    rw [poolCut,Nat.one_mul]
    by_cases high : 1 < across G (incidence b) S
    · have fat := totalExtra lo (poolSlack G touch high)
      have h := Nat.mul_le_mul_left (G.vs.length+1) (Nat.succ_le_of_lt fat)
      have upper := Nat.le_trans (markCutMax G sub b) (boundSize G S)
      rw [Nat.mul_succ] at h
      unfold incidence at *
      omega
    · have u := lessTotal (g:=fun p=>across G (incidence p) S) (l:=L) (f:=fun _=>1) lo
      rw [constTotal,Nat.mul_one] at u
      have := Nat.mul_le_mul_left (G.vs.length+1) u
      unfold incidence at *
      omega

end
end Recovery

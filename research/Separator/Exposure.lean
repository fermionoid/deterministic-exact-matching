import Separator.Averaging

/-! Costs to leave a prescribed vertex and one of two roots exposed. -/
namespace Separator
open CliqueCompletion
noncomputable section
open Classical
variable {V : Type}

def cut (p : V → V) (x : V) (i : V) := if i = x ∨ i = p x then i else p i

def join (p : V → V) (x y : V) (i : V) :=
  if i = x then y else if i = y then x else p i

variable [DecidableEq V]

theorem cutLegal {G : Graph V} {p : V → V} (hp : Legal G p) (x : V) :
    Legal G (cut p x) := by
  have h := hp.1
  unfold CliqueCompletion.Inv at h
  constructor
  · intro i
    by_cases ne : i = x ∨ i = p x
    · simp [cut,ne]
    · have h2 : ¬(p i = x ∨ p i = p x) := by grind
      simp [cut,ne,h2,h i]
  · intro i
    have := hp.2 i
    simp only [cut]
    grind

theorem cutFree (G : Graph V) (b : V → V) (x : V) :
    cost G b (cut b x) = 0 := by
  rw [← base_zero G b]
  apply changeTotal
  intro i _
  unfold charge cut
  split <;> simp

omit [DecidableEq V] in
theorem joinLegal {G : Graph V} {p : V → V} (hp : Legal G p)
    {x y : V} (xy : x ≠ y) (px : p x = x) (py : p y = y) (edge : G.edge x y) :
    Legal G (join p x y) := by
  have h := hp.1
  unfold CliqueCompletion.Inv at h
  constructor
  · intro i
    unfold join
    grind
  · intro i
    have := hp.2 i
    have := G.sym edge
    unfold join
    grind

theorem update2 {G : Graph V} {b p q : V → V} {x y : V} (xy : x ≠ y)
    (changed : ∀ i, i ≠ x → i ≠ y → charge b q i = charge b p i) :
    cost G b q + charge b p x + charge b p y =
    cost G b p + charge b q x + charge b q y := by
  have mem : y ∈ G.vs.erase x := (List.mem_erase_of_ne (Ne.symm xy)).mpr (G.full y)
  have n : (G.vs.erase x).Nodup := G.unique.erase x
  have c : costOn ((G.vs.erase x).erase y) b q = costOn ((G.vs.erase x).erase y) b p := by
    apply changeTotal
    intro i hi
    exact changed i (fun e => G.unique.not_mem_erase (e ▸ List.erase_subset hi))
      (fun e => n.not_mem_erase (e ▸ hi))
  unfold cost
  rw [eraseCost _ b q x (G.full x), eraseCost _ b q y mem, c,
      eraseCost _ b p x (G.full x), eraseCost _ b p y mem]
  omega

theorem restoreFree {G : Graph V} {b p : V → V} {x : V} (neq : x ≠ b x)
    (hb : Legal G b) :
    cost G b (join p x (b x)) ≤ cost G b p := by
  have back := hb.1 x
  have h := update2 (G:=G) (b:=b) (p:=p) (q:=join p x (b x)) neq
    (by intro i ix iy; simp [charge,join,ix,iy])
  have h0 : charge b (join p x (b x)) x = 0 := by simp [charge,join]
  have h1 : charge b (join p x (b x)) (b x) = 0 := by simp [charge,join,back,Ne.symm neq]
  omega

theorem positiveCharge {G : Graph V} {b p : V → V} {i : V}
    (moved : p i ≠ i) (diff : p i ≠ b i) :
    0 < cost G b p := by
  have h := totalTerm (charge b p) (G.full i)
  rw [show charge b p i = 1 by simp [charge,moved,diff]] at h
  exact h

/-- An exposed x can move through a still intact base pair. -/
theorem pivot {G : Graph V} {b p : V → V} {r s x y : V}
    (ep : Exposes G r s x p) (edge : G.edge x y)
    (ny : b y ≠ y) (intact : p y = b y) :
    ∃ q, Exposes G r s (b y) q ∧ cost G b q ≤ cost G b p + 2 := by
  obtain ⟨hp, a, ha, xa, fix⟩ := ep
  have inv := hp.1
  unfold CliqueCompletion.Inv at inv
  have xy : x ≠ y := by grind
  let f := cut p y
  let q := join f x y
  have fx : f x = x := by unfold f cut; grind
  have fy : f y = y := by simp [f,cut]
  have hq := joinLegal (cutLegal hp y) xy fx fy edge
  have c1 := update2 (G:=G) (b:=b) (p:=p) (q:=f) (Ne.symm ny)
    (by intro i h k; simp [charge,f,cut,h,intact,k])
  have c2 := update2 (G:=G) (b:=b) (p:=f) (q:=q) xy
    (by intro i h k; simp [charge,q,join,h,k])
  have c3 : charge b f y = 0 := by simp [charge,fy]
  have c4 : charge b f (b y) = 0 := by simp [f,charge,cut,intact]
  have small (i : V) : charge b q i ≤ 1 := by unfold charge; split <;> omega
  refine ⟨q, ⟨hq, a, ha, ?_, ?_⟩, ?_⟩
  · grind
  · intro i
    unfold q join f cut
    grind
  · have := small x
    have := small y
    omega

/-- If the exposure at x disturbs a different intact base pair, there
is a cheaper exposure at x or at one endpoint of that pair. -/
theorem nearer {G : Graph V} {b p : V → V} {r s x y : V}
    (hb : Legal G b) (bb : Pair b r s)
    (ep : Exposes G r s x p) (yb : y ≠ b y) (dist : y ≠ x) (dist' : b y ≠ x)
    (lost : p y ≠ b y) :
    (∃ q, Exposes G r s x q ∧ cost G b q < cost G b p) ∨
    (∃ q, Exposes G r s y q ∧ cost G b q < cost G b p) ∨
    (∃ q, Exposes G r s (b y) q ∧ cost G b q < cost G b p) := by
  obtain ⟨rs,fix⟩ := bb
  obtain ⟨hp, a, ha, xa, fp⟩ := ep
  have back := hb.1 y
  have pinv := hp.1
  unfold CliqueCompletion.Inv at pinv
  obtain ⟨w,hw,wa⟩ : ∃ w, (w = r ∨ w = s) ∧ w ≠ a := by
    rcases ha with h|h
    · exact ⟨s,.inr rfl,by grind⟩
    · exact ⟨r,.inl rfl,by grind⟩
  have bypair (i : V) : b i = i ↔ i = a ∨ i = w := by grind
  by_cases wx : x = w
  · exact .inl ⟨b,⟨hb,a,ha,xa,by grind⟩,by
      rw [base_zero]; exact positiveCharge (i:=y) (by grind) lost⟩
  have hf := cutLegal hb y
  have holes (i : V) : cut b y i = i ↔ i = y ∨ i = b y ∨ i = a ∨ i = w := by
    unfold cut; grind
  obtain ⟨z,u,v,S,wz,_,hz,hz',hu,hv,c,_,_,fu,fv,_,_,epoint,untouched,_⟩ :=
    move hf hp b w ((holes w).mpr (by grind)) (by grind)
      (fun _ => False) id (by intro; rfl) (by intro; rfl)
  rw [cutFree] at c
  have alt : z = x ∨ z = y ∨ z = b y := by grind
  have paid (i : V) (a1 : i ≠ z) (a2 : i = y ∨ i = b y) : 0 < cost G b v := by
    have vm : v i ≠ i := by specialize fv i; grind
    -- Outside the exchanged path the original partner is preserved.
    have fni : ¬ S i := by
      intro si
      have := epoint i si (.inl ((holes i).mpr (by grind)))
      grind
    have := untouched i fni
    exact positiveCharge vm (by grind)
  rcases alt with h|h|h
  · have pay := paid y (by grind) (.inl rfl)
    have ey : G.edge y (b y) := (hb.2 y).resolve_left (Ne.symm yb)
    have q := joinLegal hu yb (by specialize fu y; grind)
      (by specialize fu (b y); grind) ey
    have cheap := restoreFree (G:=G) (p:=u) yb hb
    refine .inl ⟨_, ⟨q,a,ha,xa,?_⟩, by omega⟩
    intro i
    unfold join
    specialize fu i
    grind
  · have pay := paid (b y) (by grind) (.inr rfl)
    refine .inr (.inr ⟨_,⟨hu,a,ha,by grind,?_⟩, by omega⟩)
    intro i; specialize fu i; grind
  · have pay := paid y (by grind) (.inl rfl)
    refine .inr (.inl ⟨_,⟨hu,a,ha,by grind,?_⟩, by omega⟩)
    intro i; specialize fu i; grind

/-- Unreachable vertices get a sentinel larger than the horizon. -/
structure Distances (G : Graph V) (b : V → V) (r s : V) (T : Nat) (d : V → Nat) : Prop where
  bounded : ∀ x, d x ≤ T+1
  cheap : ∀ x p, Exposes G r s x p → 2*d x ≤ cost G b p + 1
  witness : ∀ x, d x ≤ T → ∃ p, Exposes G r s x p ∧ cost G b p ≤ 2*d x ∧
    ∀ q, Exposes G r s x q → cost G b p ≤ cost G b q

theorem distances (G : Graph V) (b : V → V) (r s : V) (T : Nat) :
    ∃ d, Distances G b r s T d := by
  have pick (x : V) : ∃ k, k ≤ T+1 ∧ (∀ p, Exposes G r s x p → 2*k ≤ cost G b p + 1) ∧
      (k ≤ T → ∃ p, Exposes G r s x p ∧ cost G b p ≤ 2*k ∧
        ∀ q, Exposes G r s x q → cost G b p ≤ cost G b q) := by
    by_cases h : ∃ p, Exposes G r s x p
    · obtain ⟨p0,h0⟩ := h
      obtain ⟨j,⟨p,hp,pc⟩,lo⟩ :=
        leastNat (fun j => ∃ q, Exposes G r s x q ∧ cost G b q = j)
          (n:=cost G b p0) ⟨p0,h0,rfl⟩
      have le (q : V → V) (hq : Exposes G r s x q) := lo _ ⟨q,hq,rfl⟩
      refine ⟨min (T+1) ((j+1)/2),by omega, fun q hq => by have := le q hq; omega, ?_⟩
      intro hh
      exact ⟨p,hp,by omega,fun q hq => pc ▸ le q hq⟩
    · exact ⟨T+1,by omega,fun p hp => (h ⟨p,hp⟩).elim,by omega⟩
  exact ⟨fun i => choose (pick i),
    fun i => (choose_spec (pick i)).1,fun i => (choose_spec (pick i)).2.1,
    fun i => (choose_spec (pick i)).2.2⟩

theorem zeroRoot {G : Graph V} {b : V → V} {r s : V} {T : Nat} {d : V → Nat}
    (hb : Legal G b) (bb : Pair b r s) (dist : Distances G b r s T d) :
    d r = 0 ∧ d s = 0 := by
  have h := dist.cheap r b ⟨hb,s,.inr rfl,bb⟩
  have h' := dist.cheap s b ⟨hb,r,.inl rfl,revPair bb⟩
  rw [base_zero] at h h'
  omega

/-- A reached vertex can only have neighbors in a reached pair by the next level. -/
theorem neighbor {G : Graph V} {b : V → V} {r s : V} {T : Nat} {d : V → Nat}
    (hb : Legal G b) (bb : Pair b r s) (dist : Distances G b r s T d)
    {x y : V} (hx : d x ≤ T) (e : G.edge x y) :
    d y ≤ d x + 1 ∨ d (b y) ≤ d x + 1 := by
  obtain ⟨zr,zs⟩ := zeroRoot hb bb dist
  by_cases nt : b y = y
  · have := (bb.2 y).mp nt
    grind
  by_cases eq : y = x ∨ b y = x
  · grind
  obtain ⟨p,ep,c,minim⟩ := dist.witness x hx
  by_cases good : p y = b y
  · obtain ⟨q,hq,t⟩ := pivot ep e nt good
    have := dist.cheap _ _ hq
    omega
  rcases nearer hb bb ep (Ne.symm nt) (by grind) (by grind) good with
    ⟨q,hq,lt⟩|⟨q,hq,lt⟩|⟨q,hq,lt⟩
  · have := minim q hq; omega
  · have := dist.cheap _ _ hq; omega
  · have := dist.cheap _ _ hq; omega

def Clique (G : Graph V) (K : V → Prop) := ∀ i j, K i → K j → i ≠ j → G.edge i j

theorem bigArrival {G : Graph V} {b : V → V} {r s : V} {T : Nat} {d : V → Nat}
    (hb : Legal G b) (bb : Pair b r s) (dist : Distances G b r s T d)
    {K : V → Prop} (cl : Clique G K) {W : Nat}
    (wsize : size G (fun i => ¬K i) = W) (wp : 1 ≤ W) :
    ∃ U : V → Prop, ∃ j, size G U ≤ 5*W ∧
      ∀ v, ¬U v → j ≤ d v ∧ d v ≤ j+1 := by
  let bad (v : V) := ¬K v ∨ ¬K (b v)
  have badBound : size G bad ≤ 2*W := by
    have h := unionBound (G:=G) (A:= fun i => ¬K i) (B:=fun i => ¬K (b i))
      (C:=bad) (fun _ a => a)
    have inv := invSize G hb.1 (fun i => ¬K i)
    change size G (fun i => ¬K (b i)) = _ at inv
    omega
  by_cases has : ∃ x, K x ∧ d x ≤ T
  · obtain ⟨x0,b0,bnd⟩ := has
    obtain ⟨p0,e0,c0,_⟩ := dist.witness x0 bnd
    obtain ⟨w,⟨x,p,kx,ep,eq⟩,low⟩ :=
      leastNat (fun w => ∃ y q, K y ∧ Exposes G r s y q ∧ cost G b q = w)
        (n:=cost G b p0) ⟨x0,p0,b0,e0,rfl⟩
    have maxW := low _ ⟨x0,p0,b0,e0,rfl⟩
    have dxx := dist.cheap x p ep
    obtain ⟨q0,hqx,qc,_⟩ := dist.witness x (by omega)
    have minW := low _ ⟨x,q0,kx,hqx,rfl⟩
    let U := fun i => bad i ∨ i = r ∨ i = s ∨ i = b x
    have sz : size G U ≤ 5*W := by
      have h1 := unionBound (G:=G) (C:=fun i=>i=s ∨ i=b x)
        (A:=fun i=>i=s) (B:=fun i=>i=b x) (by grind)
      have h2 := unionBound (G:=G) (C:=fun i=>i=r ∨ i=s ∨ i=b x)
        (A:=fun i=>i=r) (B:=fun i=>i=s ∨ i=b x) (by grind)
      have h3 := unionBound (G:=G) (C:=U) (A:=bad)
        (B:=fun i=>i=r ∨ i=s ∨ i=b x) (fun _ h => h)
      rw [singleton, singleton] at h1
      rw [singleton] at h2
      omega
    refine ⟨U,d x,sz,?_⟩
    intro i gi
    have ki : K i := by unfold U bad at gi; grind
    have km : K (b i) := by unfold U bad at gi; grind
    have proper : b i ≠ i := by
      intro h
      have := (bb.2 i).mp h
      unfold U at gi; grind
    have different : b i ≠ x := by
      have := hb.1 i
      unfold U at gi
      grind
    have least : d x ≤ d i := by
      by_cases di : d i ≤ T
      case neg => omega
      obtain ⟨q,eqi,c,_⟩ := dist.witness i di
      have := low _ ⟨i,q,ki,eqi,rfl⟩
      have := dist.cheap x p ep
      omega
    by_cases ix : i = x
    · rw [ix]; omega
    have intact : p (b i) = b (b i) := by
      by_cases h : p (b i) = b (b i)
      · exact h
      have bi := hb.1 i
      have nq : b i ≠ b (b i) := by rw [bi]; exact proper
      rcases nearer hb bb ep nq different (by rwa [bi]) h with
        ⟨q,hq,c⟩|⟨q,hq,c⟩|⟨q,hq,c⟩
      · have := low _ ⟨x,q,kx,hq,rfl⟩; omega
      · have := low _ ⟨b i,q,km,hq,rfl⟩; omega
      · have := low _ ⟨b (b i),q,by rwa [bi],hq,rfl⟩; omega
    obtain ⟨q,hq,c⟩ := pivot ep (cl x (b i) kx km (Ne.symm different))
      (by rw [hb.1]; exact Ne.symm proper) intact
    rw [hb.1 i] at hq
    have := dist.cheap i q hq
    exact ⟨least, by omega⟩
  · refine ⟨bad,T+1,by omega,?_⟩
    intro i gi
    have ki : K i := by unfold bad at gi; grind
    have di : ¬d i ≤ T := fun h => has ⟨i,ki,h⟩
    have := dist.bounded i
    omega

end
end Separator

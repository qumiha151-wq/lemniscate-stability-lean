import SolitonClassification.Families.Selection

/-! # Dyadic cubes with separate faces -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Families

/-- Two points of the same fine cell remain together at every coarser scale. -/
theorem floor_order {x y : ℝ} {k : ℕ} (h : 0<k) (i : ⌊x⌋<⌊y⌋) :
    ⌊k*x⌋<⌊k*y⌋ := by
  have e : (⌊x⌋:ℝ)+1 ≤ (⌊y⌋:ℝ) := by exact_mod_cast (Int.add_one_le_of_lt i)
  have p : (k:ℝ)*x < k*(⌊y⌋:ℝ) :=
    mul_lt_mul_of_pos_left ((Int.lt_floor_add_one x).trans_le e) (by positivity)
  have q : (k:ℝ)*(⌊y⌋:ℝ) ≤ k*y := mul_le_mul_of_nonneg_left (Int.floor_le _) (by positivity)
  have A : ⌊(k:ℝ)*x⌋ < (k:ℤ)*⌊y⌋ := Int.floor_lt.mpr (by simpa using p)
  have B : (k:ℤ)*⌊y⌋ ≤ ⌊(k:ℝ)*y⌋ := Int.le_floor.mpr (by simpa using q)
  exact A.trans_le B

theorem coarse {x y : ℝ} {n m : ℕ} (h : n ≤ m)
    (e : ⌊(2:ℝ)^m*x⌋=⌊(2:ℝ)^m*y⌋) : ⌊(2:ℝ)^n*x⌋=⌊(2:ℝ)^n*y⌋ := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  have w : ⌊((2^k:ℕ):ℝ)*(2^n*x)⌋=⌊((2^k:ℕ):ℝ)*(2^n*y)⌋ := by
    push_cast;rw [←mul_assoc,←pow_add,Nat.add_comm k,←mul_assoc,←pow_add,Nat.add_comm k]
    exact e
  rcases lt_trichotomy ⌊(2:ℝ)^n*x⌋ ⌊(2:ℝ)^n*y⌋ with i|i|i
  · exact ((floor_order (k:=2^k) (by positivity) i).ne w).elim
  · exact i
  · exact ((floor_order (k:=2^k) (by positivity) i).ne w.symm).elim

variable {d : ℕ}

abbrev GridIndex (d : ℕ) := ℕ × (Fin d → ℤ)
def address (n : ℕ) (x : Space d) (i : Fin d) := ⌊(2:ℝ)^n*x i⌋
def cell (k : GridIndex d) := {x : Space d | address k.1 x=k.2}

theorem grid_nested {i j : GridIndex d} {x : Space d} (l : i.1 ≤ j.1)
    (p : x∈cell i) (q : x∈cell j) : cell j ⊆ cell i := by
  intro y hy
  change address j.1 y=j.2 at hy
  change address i.1 y=i.2
  rw [←show address i.1 x=i.2 from p]
  exact funext (fun t => coarse l (congrFun (hy.trans (Eq.symm q)) t))

end ClosedSimilarity.Families

namespace ClosedSimilarity.Families

variable {d : ℕ} {V : Set (Space d)}

theorem cell_diameter {n : ℕ} {x y : Space d} (q : address n x=address n y) :
    dist x y < (1/2:ℝ)^n := by
  apply (dist_pi_lt_iff (by positivity)).mpr
  intro i
  have a := Int.floor_eq_iff.mp (show ⌊(2:ℝ)^n*x i⌋=⌊(2:ℝ)^n*y i⌋ from congrFun q i)
  have b := Int.floor_le ((2:ℝ)^n*y i)
  have c := Int.lt_floor_add_one ((2:ℝ)^n*y i)
  rw [Real.dist_eq,div_pow,one_pow,lt_div_iff₀ (by positivity),mul_comm,←abs_of_pos
    (show 0<(2:ℝ)^n by positivity),←abs_mul,abs_lt]
  constructor <;> linarith only [a.1,a.2,b,c]

def picked (V : Set (Space d)) (i : GridIndex d) :=
  cell i ⊆ V ∧ ∀ j : GridIndex d,j.1 < i.1 → cell i ⊆ cell j → ¬cell j ⊆ V

theorem first_cell (o : IsOpen V) (x : Space d) (h : x∈V) :
    ∃ i : GridIndex d,picked V i ∧ x∈cell i := by
  classical
  obtain ⟨r,rp,b⟩ := Metric.isOpen_iff.mp o x h
  obtain ⟨n,q⟩ := exists_pow_lt_of_lt_one rp (show (1/2:ℝ)<1 by norm_num)
  have e : ∃ m,cell (m,address m x) ⊆ V :=
    ⟨n,fun y hy => b ((cell_diameter (x:=y) (y:=x) (n:=n) hy).trans q)⟩
  let k := Nat.find e
  refine ⟨(k,address k x),⟨Nat.find_spec e,?_⟩,rfl⟩
  intro j l c r
  have z : address j.1 x=j.2 := c (show x ∈ cell (k,address k x) from rfl)
  exact Nat.find_min e l (by rw [z,Prod.mk.eta];exact r)

end ClosedSimilarity.Families

namespace ClosedSimilarity.Families

variable {d : ℕ} {V : Set (Space d)}

theorem address_unique {i j : GridIndex d} {x : Space d}
    (a : picked V i) (b : picked V j) (m : x∈cell i) (l : x∈cell j) : i=j := by
  rcases lt_trichotomy i.1 j.1 with h|h|h
  · exact (b.2 i h (grid_nested h.le m l) a.1).elim
  · apply Prod.ext h
    change address i.1 x=i.2 at m
    rw [h] at m
    exact m.symm.trans l
  · exact (a.2 j h (grid_nested h.le l m) b.1).elim

theorem disjoint_grid (o : IsOpen V) :
    Split (fun s : Set (Space d) => ∃ k : GridIndex d,s=cell k) V := by
  refine ⟨{k : GridIndex d // picked V k},inferInstance,fun k => cell k.1,
    fun k => ⟨k.1,rfl⟩,?_,?_⟩
  · intro x
    exact ⟨fun h => (first_cell o x h).elim (fun k r => ⟨⟨k,r.1⟩,r.2⟩),
      fun ⟨k,h⟩ => k.2.1 h⟩
  · exact fun _ _ i j m l => Subtype.ext (address_unique i.2 j.2 m l)

end ClosedSimilarity.Families

namespace ClosedSimilarity.Families

variable {d : ℕ}

def cube (n : ℕ) := {x : Space n | ∀ i,x i∈Ioo (0:ℝ) 1}

def free (k : GridIndex d) (x : Space d) : Finset (Fin d) :=
  Finset.univ.filter (fun i => (k.2 i:ℝ)<(2:ℝ)^k.1*x i)

def face (k : GridIndex d) (S : Finset (Fin d)) :=
  {x | x∈cell k ∧ free k x=S}

theorem face_split (k : GridIndex d) :
    Split (fun s => ∃ S,s=face k S) (cell k) := by
  refine ⟨Finset (Fin d),inferInstance,face k,fun i => ⟨i,rfl⟩,?_,?_⟩
  · intro x;exact ⟨fun hx => ⟨_,hx,rfl⟩,fun ⟨_,hx,_⟩ => hx⟩
  · exact fun _ _ _ _ i j => i.2.symm.trans j.2

theorem in_cell {k : GridIndex d} {x : Space d} (h : x ∈ cell k) (i : Fin d) :
    (k.2 i:ℝ)≤(2:ℝ)^k.1*x i ∧ (2:ℝ)^k.1*x i<(k.2 i:ℝ)+1 :=
  Int.floor_eq_iff.mp (congrFun (show address k.1 x=k.2 from h) i)

theorem free_iff {k : GridIndex d} {x : Space d} {S : Finset (Fin d)}
    (h : x ∈ face k S) (i : Fin d) :
    i∈S ↔ (k.2 i:ℝ)<(2:ℝ)^k.1*x i := by
  rw [←h.2]
  simp [free]

def index (S : Finset (Fin d)) := Fintype.equivFin (↥S)

def read (k : GridIndex d) (S : Finset (Fin d)) (x : Space d)
    (j : Fin (Fintype.card (↥S))) :=
  let i := ((index S).symm j).1
  (2:ℝ)^k.1*x i - k.2 i

def put (k : GridIndex d) (S : Finset (Fin d)) (y : Space (Fintype.card (↥S))) (i : Fin d) :=
  ((k.2 i:ℝ) + if h : i∈S then y (index S ⟨i,h⟩) else 0)/(2:ℝ)^k.1

theorem read_an (k : GridIndex d) (S : Finset (Fin d)) : ContDiff ℝ ω (read k S) := by
  apply contDiff_pi.mpr;intro j;unfold read;dsimp only;fun_prop

theorem put_an (k : GridIndex d) (S : Finset (Fin d)) : ContDiff ℝ ω (put k S) := by
  apply contDiff_pi.mpr;intro i;unfold put;split <;> fun_prop

end ClosedSimilarity.Families

#print axioms ClosedSimilarity.Families.grid_nested
#print axioms ClosedSimilarity.Families.cell_diameter
#print axioms ClosedSimilarity.Families.first_cell
#print axioms ClosedSimilarity.Families.disjoint_grid
#print axioms ClosedSimilarity.Families.read_an
#print axioms ClosedSimilarity.Families.put_an

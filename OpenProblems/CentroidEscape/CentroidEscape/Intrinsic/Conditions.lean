import CentroidEscape.Intrinsic.Flow

/-! Integer checks for alignment and positive observations. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace CentroidEscape.Intrinsic
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open Real

def Near (l : List ℤ) (d n : ℤ) := |last l-n*grid| *d ≤ grid
instance (l : List ℤ) (d n : ℤ) : Decidable (Near l d n) := by unfold Near; infer_instance

def Targets (v : Lines) (a b c : ℤ) :=
  Near v.p 100 a ∧ Near v.g 100 b ∧ Near v.h 100 c
instance (v : Lines) (a b c : ℤ) : Decidable (Targets v a b c) := by
  unfold Targets; infer_instance

def Central (v : Lines) :=
    Near v.p (10^18) 0 ∧ Near v.g (10^18) 0 ∧
    31415926535897932384*grid ≤ 10^19*last v.h ∧
    10^19*last v.h ≤ 31415926535897932385*grid
instance (v : Lines) : Decidable (Central v) := by unfold Central; infer_instance

def Stops (s : Family) := Central s.y ∧ Targets s.a 1 0 0 ∧ Targets s.b 0 1 0 ∧
  Targets s.c 0 0 1
instance (s : Family) : Decidable (Stops s) := by unfold Stops; infer_instance

theorem Near.correct {l : List ℤ} {d n : ℤ} (h : Near l d n) (hd : 0 < d) :
    |draw l π - n| ≤ 1/(d:ℝ) := by
  have pg : 0 < (grid:ℝ) := by exact_mod_cast grid_pos
  have pd : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [last_value,div_sub' pg.ne',mul_comm (grid:ℝ) (n:ℝ),abs_div,abs_of_pos pg,div_le_div_iff₀ pg pd,one_mul]
  unfold Near at h
  exact_mod_cast h

theorem Targets.correct {v : Lines} {a b c : ℤ} (h : Targets v a b c) :
    ‖endValue v - ![(a:ℝ),(b:ℝ),(c:ℝ)]‖ ≤ 1/100 := by
  obtain ⟨u,w,z⟩ := h
  have f := u.correct (by decide)
  have g := w.correct (by decide)
  have e := z.correct (by decide)
  norm_num at f g e
  exact le_three f g e

theorem Central.angle {v : Lines} (h : Central v) : |draw v.h π - π| ≤ shot/100 := by
  obtain ⟨_,_,l,u⟩ := h
  have p : 0 < (grid:ℝ) := by exact_mod_cast grid_pos
  have a : 31415926535897932384/10^19 ≤ draw v.h π := by
    rw [last_value,div_le_div_iff₀ (by norm_num) p,mul_comm (last v.h:ℝ)]
    exact_mod_cast l
  have b : draw v.h π ≤ 31415926535897932385/10^19 := by
    rw [last_value,div_le_div_iff₀ p (by norm_num),mul_comm (last v.h:ℝ)]
    exact_mod_cast u
  unfold shot
  rw [abs_le]
  constructor <;> linarith only [a,b,pi_lt_d20,pi_gt_d20]

theorem Stops.valid {s : Family} (h : Stops s) : Aligned s := by
  obtain ⟨y,a,b,c⟩ := h
  refine ⟨?_,?_,?_,?_⟩
  · have hp := y.1.correct (by decide)
    have hg := y.2.1.correct (by decide)
    apply le_three
    · change |draw s.y.p π-0| ≤ _
      norm_num [shot] at hp ⊢
      exact hp
    · change |draw s.y.g π-0| ≤ _
      norm_num [shot] at hg ⊢
      exact hg
    · exact y.angle
  · simpa only [Int.cast_one,Int.cast_zero,i₀] using a.correct
  · simpa only [Int.cast_one,Int.cast_zero,i₁] using b.correct
  · simpa only [Int.cast_one,Int.cast_zero,i₂] using c.correct

end

section

open Real

def Seen (s : Family) :=
    (Symmetric s.y ∧ Symmetric s.a ∧ Symmetric s.b ∧ Symmetric s.c) ∧
    1351*grid ≤ 1000*first s.y.f ∧
    99*grid ≤ 100*s.y.c ∧ 1000*s.y.c ≤ 999*grid ∧
    191*baseAt s.y.f ≤ 100*probe s.y.f ∧
    baseAt s.y.g ≤ probe s.y.g ∧ 5*probe s.y.g ≤ 7*baseAt s.y.g ∧
    301*baseAt s.y.h ≤ 1000*probe s.y.h ∧ 1000*probe s.y.h ≤ 309*baseAt s.y.h
instance (s : Family) : Decidable (Seen s) := by unfold Seen; infer_instance

theorem baseAt_pos (l : List ℤ) : 0 < (baseAt l:ℝ) := by
  have p := grid_pos
  exact_mod_cast (show 0 < baseAt l by unfold baseAt; positivity)

theorem Seen.valid {s : Family} (e : Seen s) : Samples s := by
  obtain ⟨h,a,b,c,u,v,w,k,l⟩ := e
  have pg : 0 < (grid:ℝ) := by exact_mod_cast grid_pos
  refine ⟨h,?_,⟨?_,?_⟩,?_⟩
  · rw [first_value,div_le_div_iff₀ (by norm_num) pg,mul_comm (first s.y.f:ℝ)]
    exact_mod_cast a
  · rw [constant,div_le_div_iff₀ (by norm_num) pg,mul_comm (s.y.c:ℝ)]
    exact_mod_cast b
  · rw [constant,div_le_div_iff₀ pg (by norm_num),mul_comm (s.y.c:ℝ)]
    exact_mod_cast c
  intro t ht
  rw [at_probe ht,at_probe ht,at_probe ht]
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [div_le_div_iff₀ (by norm_num) (baseAt_pos _),mul_comm (probe s.y.f:ℝ)]
    exact_mod_cast u
  · rw [le_div_iff₀ (baseAt_pos _),one_mul]
    exact_mod_cast v
  · rw [div_le_div_iff₀ (baseAt_pos _) (by norm_num),mul_comm (probe s.y.g:ℝ)]
    exact_mod_cast w
  · rw [div_le_div_iff₀ (by norm_num) (baseAt_pos _),mul_comm (probe s.y.h:ℝ)]
    exact_mod_cast k
  · rw [div_le_div_iff₀ (baseAt_pos _) (by norm_num),mul_comm (probe s.y.h:ℝ)]
    exact_mod_cast l

/-- The input consists exclusively of signed integer inequalities. -/
theorem via_integers {s : Family} (h : Sound s) (g : Stops s) (r : Seen s) :
    ∃ L c : ℝ, 0 < L ∧ L ≤ 15/2 ∧ 1/60 < c ∧ Escaping L c :=
  escape_of_family h g.valid r.valid

end

end CentroidEscape.Intrinsic

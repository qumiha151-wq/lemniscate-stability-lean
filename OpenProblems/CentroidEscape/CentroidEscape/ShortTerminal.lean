import CentroidEscape.ShortTrace
import CentroidEscape.ShortCenter
import CentroidEscape.ShortPosition
import CentroidEscape.ShortCurvature

noncomputable section
open Set Real
open scoped Topology
namespace CentroidEscape.Short
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

abbrev Three := Fin 3 → ℝ
def δ : ℝ := 1/10^17
def unit (i : Fin 3) : Three := Pi.single i 1
theorem unit_norm (i : Fin 3) : ‖unit i‖=1 := by
  simp [unit,Pi.norm_single]

def T : ℝ := stop 24
def seed : Three := ![13628813073064658672454049256/10^28,
                       30117335984742088709449707453/10^28,T]
def near (i : Fin 3) := seed + δ • unit i
theorem time_param : seed 2 = T := rfl
theorem t_pos : 0 < T := by norm_num [T,stop,step,H,num,den]
theorem t_min : 1 ≤ T := by norm_num [T,stop,step,H,num,den]

def U := T+1/10^6
theorem t_sub : T ≤ U := by unfold U; linarith
theorem u_pos : 0 < U := t_pos.trans_le t_sub
theorem u_max : U ≤ 15/2 := by norm_num [U,T,stop,step,H,num,den]

def trace (p : Three) (t : ℝ) := shootingFlow U u_pos.le t (shootingInitial p)
def F := actualShootingMap U u_pos.le
def G (p : Three) (t : ℝ) := shootingProjection (trace p t)
def W (p : Three) (t : ℝ) := shootingProjection (clippedField (trace p t))

theorem terminal {p : Three} (h : p 2 = T) : F p = shootingProjection (trace p T) := by
  rw [F,actualShootingMap,h]; rfl

theorem Chain.result {u v : Node} (k : Chain 24 u v) {p : Three}
    (s : shootingInitial p = nodeValue u) :
    (∀ t ∈ Icc 0 T, trace p t ∈ innerWeightedTube) ∧
    ‖trace p T-nodeValue v‖ ≤ (1:ℝ)/10^25 := by
  have a : trace p 0 = nodeValue u := by rw [trace,shootingFlow_zero,s]
  exact k.complete (f:=trace p) a (fun _ h => shootingFlow_derivative _ _ _ ⟨h.1,h.2.trans t_sub⟩)

theorem center_result :
    (∀ t ∈ Icc 0 T, trace seed t ∈ innerWeightedTube) ∧
    ‖trace seed T-nodeValue Center.v24‖ ≤ (1:ℝ)/10^25 := by
  apply Center.cover.result
  ext i
  fin_cases i <;> norm_num [Center.v0,seed,nodeValue,shootingInitial,S]

theorem probe_position :
    ‖trace (near 0) T-nodeValue Position.v24‖ ≤ (1:ℝ)/10^25 := by
  refine (Position.cover.result (p:=near 0) ?_).2
  ext i
  fin_cases i <;> norm_num [Position.v0,near,unit,δ,seed,nodeValue,shootingInitial,S]

theorem probe_curvature :
    ‖trace (near 1) T-nodeValue Curvature.v24‖ ≤ (1:ℝ)/10^25 := by
  refine (Curvature.cover.result (p:=near 1) ?_).2
  ext i
  fin_cases i <;> norm_num [Curvature.v0,near,unit,δ,seed,nodeValue,shootingInitial,S]


theorem final_margin (i : Fin 7) (h : i ≠ 6) :
    |nodeValue Center.v24 i| ≤ tubeRadius i-1/1000 := by
  fin_cases i <;> norm_num [nodeValue,Center.v24,S,tubeRadius] at *
  exact h rfl

theorem inside (t : ℝ) (ht : t ∈ Icc 0 U) : trace seed t ∈ innerWeightedTube := by
  rcases le_total t T with h|h
  · exact center_result.1 t ⟨ht.1,h⟩
  have z := (shootingFlow_time_lipschitz U u_pos.le (shootingInitial seed)).dist_le_mul
    t ht T ⟨t_pos.le,t_sub⟩
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h),dist_eq_norm] at z
  norm_num only [NNReal.coe_ofNat] at z
  have b : ‖trace seed t-nodeValue Center.v24‖ ≤ 1/10000 := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (trace seed T) _).trans ?_
    have n : t ≤ T+1/10^6 := ht.2
    change ‖trace seed t-trace seed T‖ ≤ _ at z
    linarith only [z,n,center_result.2]
  intro i ne
  have k := (norm_le_pi_norm _ i).trans b
  rw [Real.norm_eq_abs,Pi.sub_apply] at k
  linarith only [k,final_margin i ne,abs_sub_abs_le_abs_sub (trace seed t i) (nodeValue Center.v24 i)]

end CentroidEscape.Short
#print axioms CentroidEscape.Short.center_result
#print axioms CentroidEscape.Short.inside

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
open Real
namespace ClosedSimilarity.LowBending.ClosedFrenetCurve.ZeroTurnScalar

/-- First ten coefficients of the Taylor series of the reciprocal square root. -/
def Q (y : ℝ) : ℝ := 1+(1/2)*y+(3/8)*y^2+(5/16)*y^3+(35/128)*y^4+(63/256)*y^5+(231/1024)*y^6+(429/2048)*y^7+(6435/32768)*y^8+(12155/65536)*y^9

/-- Integrated Taylor polynomial after extracting the factor π/4. -/
def R (m : ℝ) : ℝ := 1+(1/8)*m+(3/64)*m^2+(25/1024)*m^3+(245/16384)*m^4+(1323/131072)*m^5+(7623/1048576)*m^6+(184041/33554432)*m^7+(4601025/1073741824)*m^8+(29548805/8589934592)*m^9

theorem Q_lower {y : ℝ} (hy : 0≤y) (h1 : y<1) : Q y≤1/√(1-y) := by
  have err : 0≤(46189/131072)+(20995/131072)*y+(230945/2097152)*y^2+(88825/1048576)*y^3+(1154725/16777216)*y^4+(969969/16777216)*y^5+(53348295/1073741824)*y^6+(5827965/134217728)*y^7+(165125675/4294967296)*y^8+(147744025/4294967296)*y^9 := by positivity
  have eq : (1-y)*(Q y)^2 = 1-y^10*((46189/131072)+(20995/131072)*y+(230945/2097152)*y^2+(88825/1048576)*y^3+(1154725/16777216)*y^4+(969969/16777216)*y^5+(53348295/1073741824)*y^6+(5827965/134217728)*y^7+(165125675/4294967296)*y^8+(147744025/4294967296)*y^9) := by unfold Q;ring
  have hq : 0≤Q y := by unfold Q;positivity
  have hs : 0<√(1-y) := Real.sqrt_pos.2 (by linarith)
  have hsq : (Q y*√(1-y))^2≤1 := by
    rw [mul_pow,Real.sq_sqrt (by linarith : 0≤1-y),mul_comm,eq]
    linarith only [mul_nonneg (pow_nonneg hy 10) err]
  apply (le_div_iff₀ hs).2
  nlinarith only [hsq,sq_nonneg (Q y*√(1-y)-1)]

/-- A rational supporting line at m = 5/6 yields the uniform constant. -/
theorem scalar_of_lower {m A : ℝ} (hm : 1/2<m) (lower : Real.pi/4*R m≤A) :
    112*(2*m-1)<128*(m*A)^2 := by
  let u : ℝ := (-14431632023666525/57711166318706688)
  let v : ℝ := (63532358669889461/43283374739030016)
  have m0 : 0≤m := by linarith
  have quotient : 0≤(577265280946661/1603087953297408)+(57279537117403/300578991243264)*m+(47617975533275/400771988324352)*m^2+(871070534065/11132555231232)*m^3+(577229155273/11132555231232)*m^4+(15446999029/463856467968)*m^5+(2040258077/103079215104)*m^6+(258168625/25769803776)*m^7+(29548805/8589934592)*m^8 := by positivity
  have eq : m*R m-(u+v*m)=(m-5/6)^2*((577265280946661/1603087953297408)+(57279537117403/300578991243264)*m+(47617975533275/400771988324352)*m^2+(871070534065/11132555231232)*m^3+(577229155273/11132555231232)*m^4+(15446999029/463856467968)*m^5+(2040258077/103079215104)*m^6+(258168625/25769803776)*m^7+(29548805/8589934592)*m^8) := by unfold R u v;ring
  have tangent : u+v*m≤m*R m := by
    apply sub_nonneg.mp
    rw [eq]
    exact mul_nonneg (sq_nonneg _) quotient
  have positive : 0<u+v*m := by dsimp [u,v];linarith only [hm]
  have pi' : (157/50:ℝ)≤Real.pi := by linarith only [Real.pi_gt_d2]
  have lo : (157/50/4)*(u+v*m)≤m*A := by
    calc
      _ ≤ Real.pi/4*(m*R m) := mul_le_mul (by linarith only [pi']) tangent positive.le (by positivity)
      _ = m*(Real.pi/4*R m) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left lower m0
  have power := pow_le_pow_left₀ (show 0≤(157/50/4)*(u+v*m) by positivity) lo 2
  have sq : v*(v+2*u)*(2*m-1)≤(u+v*m)^2 := by nlinarith only [sq_nonneg (v*(m-1)-u)]
  have c : 112<8*(157/50:ℝ)^2*(v*(v+2*u)) := by norm_num [u,v]
  calc
    _ < (8*(157/50:ℝ)^2*(v*(v+2*u)))*(2*m-1) :=
      mul_lt_mul_of_pos_right c (by linarith)
    _ = (8*(157/50:ℝ)^2)*(v*(v+2*u)*(2*m-1)) := by ring
    _ ≤ (8*(157/50:ℝ)^2)*(u+v*m)^2 := mul_le_mul_of_nonneg_left sq (by positivity)
    _ = 128*((157/50/4)*(u+v*m))^2 := by ring
    _ ≤ _ := by linarith only [power]

end ClosedSimilarity.LowBending.ClosedFrenetCurve.ZeroTurnScalar
#print axioms ClosedSimilarity.LowBending.ClosedFrenetCurve.ZeroTurnScalar.scalar_of_lower

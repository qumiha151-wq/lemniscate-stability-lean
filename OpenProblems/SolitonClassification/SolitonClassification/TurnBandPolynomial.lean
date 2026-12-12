import SolitonClassification.CenteredHalfSign
import SolitonClassification.ZeroTurnEllipticIntegral

noncomputable section
open Real MeasureTheory
namespace ClosedSimilarity.TurnBand
open LowBending.ClosedFrenetCurve.ZeroTurnScalar

def Q12 (y : ℝ) : ℝ := 1 + (1/2)*y^1 + (3/8)*y^2 + (5/16)*y^3 + (35/128)*y^4 + (63/256)*y^5 + (231/1024)*y^6 + (429/2048)*y^7 + (6435/32768)*y^8 + (12155/65536)*y^9 + (46189/262144)*y^10 + (88179/524288)*y^11 + (676039/4194304)*y^12

def R12 (m : ℝ) : ℝ := 1 + (1/8)*m^1 + (3/64)*m^2 + (25/1024)*m^3 + (245/16384)*m^4 + (1323/131072)*m^5 + (7623/1048576)*m^6 + (184041/33554432)*m^7 + (4601025/1073741824)*m^8 + (29548805/8589934592)*m^9 + (193947611/68719476736)*m^10 + (2591845347/1099511627776)*m^11 + (35156056117/17592186044416)*m^12

private def rem12 (y : ℝ) : ℝ := (1300075/4194304) + (2414425/16777216)*y^1 + (3380195/33554432)*y^2 + (84504875/1073741824)*y^3 + (34796125/536870912)*y^4 + (118306825/2147483648)*y^5 + (205480275/4294967296)*y^6 + (1450103655/34359738368)*y^7 + (5178941625/137438953472)*y^8 + (18675577375/549755813888)*y^9 + (33940831925/1099511627776)*y^10 + (496770358175/17592186044416)*y^11 + (457028729521/17592186044416)*y^12

set_option maxHeartbeats 800000 in
theorem series_lower {y : ℝ} (hy : 0 ≤ y) (h1 : y < 1) : Q12 y ≤ 1/√(1-y) := by
  have err : 0 ≤ rem12 y := by unfold rem12; positivity
  have eq : (1-y)*(Q12 y)^2 = 1-y^13*rem12 y := by unfold Q12 rem12; ring
  have hs : 0 < √(1-y) := sqrt_pos.2 (by linarith)
  have hsq : (Q12 y*√(1-y))^2 ≤ 1 := by
    rw [mul_pow,sq_sqrt (by linarith : 0 ≤ 1-y),mul_comm,eq]
    linarith only [mul_nonneg (pow_nonneg hy 13) err]
  apply (le_div_iff₀ hs).2
  nlinarith only [hsq,sq_nonneg (Q12 y*√(1-y)-1)]

set_option maxHeartbeats 800000 in
private theorem low {m : ℝ} (hm : 1/2 < m) (side : m ≤ 39/50)
    (bound : 2*π*(m*R12 m)^2 ≤ 9*(2*m-1)) : False := by
  let u : ℝ := (-10713264180524153908818022491044769/53687091200000000000000000000000000)
  let v : ℝ := (6038433991678257143982267660933841/4294967296000000000000000000000000)
  let t : ℝ := (39/50)
  let c : ℝ := 3.14159
  have m0 : 0 ≤ m := by linarith
  have tangent : u+v*m ≤ m*R12 m := by
    have eq : m*R12 m-(u+v*m) = (m-t)^2*((7043566193638496981471415181489/21474836480000000000000000000000) + (298570648742244519550830950487/1717986918400000000000000000000)*m^1 + (384724790752208060425979843/3435973836800000000000000000)*m^2 + (53941699437526474412513693/687194767360000000000000000)*m^3 + (98542525362013839572343/1717986918400000000000000)*m^4 + (11719185528185510506659/274877906944000000000000)*m^5 + (86943745267047699849/2748779069440000000000)*m^6 + (505241610187236117/21990232555520000000)*m^7 + (8762329861756523/549755813888000000)*m^8 + (446274704754671/43980465111040000)*m^9 + (2407824327363/439804651110400)*m^10 + (35156056117/17592186044416)*m^11) := by
      unfold R12 u v t
      ring
    apply sub_nonneg.mp
    rw [eq]
    positivity
  have pos : 0 < u+v*m := by dsimp [u,v];linarith only [hm]
  have cp : c ≤ π := by dsimp [c];linarith only [pi_gt_d6]
  have power := pow_le_pow_left₀ pos.le tangent 2
  have lo : 2*c*(u+v*m)^2 ≤ 9*(2*m-1) :=
    (mul_le_mul (by linarith only [cp] : 2*c ≤ 2*π) power (sq_nonneg _) (by positivity)).trans bound
  have strict : 0 < 2*c*(u+v*t)^2 - 9*(2*t-1) := by norm_num [c,u,v,t]
  have slope : 0 ≤ (4*c*v*(u+v*t)-18)*(m-t) := by
    apply mul_nonneg_of_nonpos_of_nonpos
    · norm_num [c,u,v,t]
    · dsimp [t];linarith only [side]
  have convex : 0 ≤ 2*c*(v*(m-t))^2 := by dsimp [c]; positivity
  linarith only [strict,slope,convex,lo]

set_option maxHeartbeats 800000 in
private theorem high {m : ℝ} (hm : 1/2 < m) (side : 7/8 ≤ m)
    (bound : 2*π*(m*R12 m)^2 ≤ 9*(2*m-1)) : False := by
  let u : ℝ := (-772478383456087017900953/2417851639229258349412352)
  let v : ℝ := (1874202040790878323914449/1208925819614629174706176)
  let t : ℝ := (7/8)
  let c : ℝ := 3.14159
  have m0 : 0 ≤ m := by linarith
  have tangent : u+v*m ≤ m*R12 m := by
    have eq : m*R12 m-(u+v*m) = (m-t)^2*((15764864968491571793897/37778931862957161709568) + (4439922797128140229591/18889465931478580854784)*m^1 + (183560461401084254015/1180591620717411303424)*m^2 + (32351302808985252253/295147905179352825856)*m^3 + (365927019780529011/4611686018427387904)*m^4 + (266245939617491491/4611686018427387904)*m^5 + (11963452965192313/288230376151711744)*m^6 + (2086878611470185/72057594037927936)*m^7 + (43118341503523/2251799813685248)*m^8 + (12990164769647/1125899906842624)*m^9 + (411970495027/70368744177664)*m^10 + (35156056117/17592186044416)*m^11) := by
      unfold R12 u v t
      ring
    apply sub_nonneg.mp
    rw [eq]
    positivity
  have pos : 0 < u+v*m := by dsimp [u,v];linarith only [hm]
  have cp : c ≤ π := by dsimp [c];linarith only [pi_gt_d6]
  have power := pow_le_pow_left₀ pos.le tangent 2
  have lo : 2*c*(u+v*m)^2 ≤ 9*(2*m-1) :=
    (mul_le_mul (by linarith only [cp] : 2*c ≤ 2*π) power (sq_nonneg _) (by positivity)).trans bound
  have strict : 0 < 2*c*(u+v*t)^2 - 9*(2*t-1) := by norm_num [c,u,v,t]
  have slope : 0 ≤ (4*c*v*(u+v*t)-18)*(m-t) := by
    apply mul_nonneg
    · norm_num [c,u,v,t]
    · dsimp [t];linarith only [side]
  have convex : 0 ≤ 2*c*(v*(m-t))^2 := by dsimp [c]; positivity
  linarith only [strict,slope,convex,lo]

theorem polynomial_band {m : ℝ} (hm : 1/2 < m)
    (bound : 2*π*(m*R12 m)^2 ≤ 9*(2*m-1)) : 39/50 < m ∧ m < 7/8 :=
  ⟨lt_of_not_ge (fun h => low hm h bound),lt_of_not_ge (fun h => high hm h bound)⟩

end ClosedSimilarity.TurnBand
#print axioms ClosedSimilarity.TurnBand.polynomial_band

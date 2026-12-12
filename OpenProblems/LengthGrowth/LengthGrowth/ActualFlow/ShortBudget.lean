import LengthGrowth.ActualFlow.ShortEndpoint

/-! Scalar budgets on a mesh of 64 shooting intervals.
The upper bounds on coefficient growth, column norms and defects are explicit
inputs here. This file verifies the exponential comparison and the complete
scalar recurrence for those inputs, including the norm change at node 30. -/

noncomputable section
namespace LengthGrowth.RotatingFront.Short.Budget

/-- Node times in quarter units before conversion to arclength. -/
def tick (i : ℕ) : ℕ :=
  if i < 16 then i else if i < 24 then 2*i-16 else 4*i-64

def t (i : ℕ) : ℝ := (tick i : ℝ) / 4

structure Row where
  m : ℕ
  z : ℕ
  e : ℕ
  d : ℕ

/-- Integer numerators in order of increasing arclength. -/
def row : ℕ → Row
  | 0 => ⟨100000001, 1615925, 483377, 121969855386272⟩
  | 1 => ⟨105449062, 1725804, 602653, 301472419650472⟩
  | 2 => ⟨227913379, 1719577, 8236302, 730232049125060⟩
  | 3 => ⟨354597913, 1505237, 124558576, 2001984932534009⟩
  | 4 => ⟨411977410, 2750828, 994542667, 6488213634964125⟩
  | 5 => ⟨364681120, 3603706, 994542667, 17597832915460244⟩
  | 6 => ⟨312363329, 3458398, 496789852, 39949290496605852⟩
  | 7 => ⟨202400921, 3238800, 31500757, 67693006949024349⟩
  | 8 => ⟨97208766, 2788741, 2901671, 87579339443296738⟩
  | 9 => ⟨98923043, 2489941, 511776, 113616340387624702⟩
  | 10 => ⟨100000001, 2869194, 963913, 147801813043063410⟩
  | 11 => ⟨93283206, 3448214, 962996, 189113704463888357⟩
  | 12 => ⟨98489530, 3918168, 481957, 245161122983918608⟩
  | 13 => ⟨165741121, 3984529, 489057, 376114841891444215⟩
  | 14 => ⟨231893411, 4721778, 542069, 681537844859051918⟩
  | 15 => ⟨279041760, 7466388, 602653, 1392250328550179423⟩
  | 16 => ⟨331563905, 11311113, 18625280422232724, 7693209186067860262⟩
  | 17 => ⟨263411669, 7924720, 1554392808484328, 29425949306546333297⟩
  | 18 => ⟨179436366, 6003646, 4570629126164, 73364881795325990789⟩
  | 19 => ⟨114275179, 6322570, 8002563640, 131548638899157117796⟩
  | 20 => ⟨105983712, 7888027, 31260016, 226214948961555896190⟩
  | 21 => ⟨93098355, 9901266, 361912, 364548660949498302393⟩
  | 22 => ⟨80848130, 10940474, 241689, 552336084454817034827⟩
  | 23 => ⟨75453631, 14580953, 242636, 814455068086089578466⟩
  | 24 => ⟨83701416, 21265865, 1170081056297496, 1910438652192320483724⟩
  | 25 => ⟨125977421, 44122604, 198962279485993822, 6889346336439048609784⟩
  | 26 => ⟨112349279, 48980903, 1325244709977912995, 21624615475637804357873⟩
  | 27 => ⟨95026281, 58502097, 12462575747453814, 56894271314941173025173⟩
  | 28 => ⟨77804083, 61203551, 33030936153908, 125708188713968170334907⟩
  | 29 => ⟨72220897, 84460759, 63558285925, 262496181985186598732131⟩
  | 30 => ⟨112780640, 141425553, 508235175794, 4963237939484126619414060⟩
  | 31 => ⟨140402913, 154945577, 2033002332928, 20731818916323989350722132⟩
  | 32 => ⟨101321730, 213086679, 1016470351586, 58145256135485762856493267⟩
  | 33 => ⟨66316896, 276908313, 63527952528, 114379739486509490017124449⟩
  | 34 => ⟨73390859, 370735026, 1985353842, 241682246542286016945921399⟩
  | 35 => ⟨58188542, 570608714, 496428740, 437957357588937563159392252⟩
  | 36 => ⟨47730300, 646047200, 992737107, 714200702909889443214737013⟩
  | 37 => ⟨47281039, 907302580, 992737107, 1159426041042557897629396068⟩
  | 38 => ⟨40642122, 1362875698, 248274556, 1760491933217688468729318496⟩
  | 39 => ⟨38101251, 1561833317, 31139645, 2605684444227879836148335773⟩
  | 40 => ⟨36208014, 2205903048, 3997781, 3783898301587168528512034752⟩
  | 41 => ⟨33453926, 2846774184, 7875190, 5344792368031226545156282694⟩
  | 42 => ⟨33180110, 3785405399, 7875190, 7528820312795588720939701856⟩
  | 43 => ⟨31748628, 5969458123, 3997781, 10453816373205723338662136354⟩
  | 44 => ⟨30635678, 6358849304, 1089724, 14353753603857787863998118585⟩
  | 45 => ⟨30844925, 8886225901, 362710, 19750111286088748071031122728⟩
  | 46 => ⟨30211591, 13134197423, 362710, 27002905479925693580929138309⟩
  | 47 => ⟨29563480, 16315071033, 362710, 36679528097520652361468877696⟩
  | 48 => ⟨29785430, 23909118690, 241541, 49935162124649511732996239283⟩
  | 49 => ⟨29515004, 28555837716, 180957, 67796834563427599282555224041⟩
  | 50 => ⟨29276966, 38907601364, 135518, 91827960618064464430004329570⟩
  | 51 => ⟨29322102, 60238165998, 127945, 124434443734154120142957484616⟩
  | 52 => ⟨29210935, 65610411098, 135518, 168430349077166892914083709392⟩
  | 53 => ⟨29141227, 90231897425, 135518, 227823511294372096629964036763⟩
  | 54 => ⟨29131255, 123290509430, 127945, 308131910050777821993195077754⟩
  | 55 => ⟨29083120, 165958443210, 124159, 416551842911042033727245655120⟩
  | 56 => ⟨29067594, 252418122000, 124159, 563048278301876142515276648916⟩
  | 57 => ⟨29051690, 279478016851, 122265, 760939543844399362467732908706⟩
  | 58 => ⟨29031682, 393333126479, 122265, 1028204500579101028485254427397⟩
  | 59 => ⟨29030819, 594812916380, 122265, 1389413428247119492822404355817⟩
  | 60 => ⟨29020262, 686866553508, 241689, 1877312510364145648189021557662⟩
  | 61 => ⟨29011505, 971976208811, 121319, 2536495849265047165241004621296⟩
  | 62 => ⟨29013512, 1245763977160, 121319, 3427368995482590346191085533293⟩
  | 63 => ⟨29008872, 1649330944443, 121319, 4631284252713540920647502072534⟩
  | _ => ⟨0, 0, 0, 0⟩

def mu (i : ℕ) : ℝ := ((row i).m : ℝ) / 10^8
def Z (i : ℕ) : ℝ := ((row i).z : ℝ) / 10^12
def eps (i : ℕ) : ℝ := ((row i).e : ℝ) / 10^40
def D (i : ℕ) : ℝ := ((row i).d : ℝ) / 10^40

def cap (i : ℕ) : ℝ := if i < 30 then 2 else 6
def incoming (i : ℕ) : ℝ :=
  if i = 0 then 0 else if i = 30 then 6 * D 29 else D (i-1)

theorem t_zero : t 0 = 0 := by norm_num [t, tick]
theorem t_last : t 64 = 48 := by norm_num [t, tick]

private def dt (i : ℕ) : ℕ := tick (i+1) - tick i
private def c (i : ℕ) : ℕ := if i < 30 then 2 else 6
private def start (i : ℕ) : ℕ :=
  if i = 0 then 0 else if i = 30 then 6 * (row 29).d else (row (i-1)).d

private def Q : ℕ := 10^40
private def A : ℕ := 256 * 10^8
private def B (i : ℕ) : ℕ := A - (row i).m * dt i
private def mainTerm (i : ℕ) : ℕ :=
  4 * Q * start i + c i * dt i *
    ((row i).e * Q + 8 * (3 * 10^20 * (row i).z + (row i).d)^2)

private def test (i : ℕ) : Bool := decide (
  tick i < tick (i+1) ∧ (row i).z ≤ 2 * 10^12 ∧ 0 < (row i).d ∧
  (row i).d < 10^31 ∧ (row i).m * dt i < A ∧
  A^64 * mainTerm i < (B i)^64 * (4 * Q * (row i).d))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem checked : ∀ i : Fin 64, test i = true := by decide +kernel

private theorem data (i : ℕ) (hi : i < 64) :
    tick i < tick (i+1) ∧ (row i).z ≤ 2 * 10^12 ∧ 0 < (row i).d ∧
    (row i).d < 10^31 ∧ (row i).m * dt i < A ∧
    A^64 * mainTerm i < (B i)^64 * (4 * Q * (row i).d) :=
  of_decide_eq_true (checked ⟨i,hi⟩)

theorem bounds (i : ℕ) (hi : i < 64) :
    t i < t (i+1) ∧ 0 ≤ mu i ∧ 0 ≤ eps i ∧ 0 ≤ Z i ∧ Z i ≤ 2 ∧
    0 < D i ∧ D i < 1 / 10^9 := by
  obtain ⟨ht,hz,hd,hd',_,_⟩ := data i hi
  unfold t mu eps Z D
  refine ⟨?_, by positivity, by positivity, by positivity, ?_, by positivity, ?_⟩
  · exact div_lt_div_of_pos_right (by exact_mod_cast ht) (by norm_num)
  · exact (div_le_iff₀ (by norm_num : (0:ℝ) < 10^12)).mpr (by exact_mod_cast hz)
  · rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 10^40)]
    rw [show (1:ℝ) / 10^9 * 10^40 = 10^31 by norm_num]
    exact_mod_cast hd'

/-- The comparison uses exp x ≤ (1-x/64)⁻⁶⁴ on every step. -/
private theorem exp_upper (a b x : ℝ) (ha : 0 < a) (hb : 0 < b)
    (eqn : b / a = -(x / 64) + 1) :
    Real.exp x * b^64 ≤ a^64 := by
  have h : b / a ≤ Real.exp (-(x/64)) := eqn.trans_le (Real.add_one_le_exp _)
  have h' := pow_le_pow_left₀ (by positivity) h 64
  rw [div_pow, ← Real.exp_nat_mul,
      show ((64:ℕ):ℝ) * -(x / 64) = -x by push_cast; ring,
      Real.exp_neg, ← one_div] at h'
  rw [div_le_div_iff₀ (by positivity) (Real.exp_pos x)] at h'
  rw [one_mul, mul_comm] at h'
  exact h'

private theorem scale_dt (i : ℕ) (hi : i < 64) :
    t (i+1) - t i = (dt i : ℝ) / 4 := by
  rw [t, t, dt, Nat.cast_sub (data i hi).1.le, sub_div]

private theorem exp_growth (i : ℕ) (hi : i < 64) :
    Real.exp (mu i * (t (i+1) - t i)) * (B i : ℝ)^64 ≤ (A:ℝ)^64 := by
  obtain ⟨_,_,_,_,hm,_⟩ := data i hi
  refine exp_upper (A:ℝ) (B i:ℝ) _ (by norm_num [A]) (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hm)) ?_
  rw [B, Nat.cast_sub hm.le, scale_dt i hi]
  unfold mu A
  push_cast
  ring

private theorem start_scaled (i : ℕ) : incoming i = (start i : ℝ) / 10^40 := by
  unfold incoming start D
  split_ifs <;> push_cast <;> ring

private theorem cap_scaled (i : ℕ) : cap i = (c i : ℝ) := by
  unfold cap c
  split <;> norm_num

private theorem main_scaled (i : ℕ) (hi : i < 64) :
    (mainTerm i : ℝ) = (4 * (Q:ℝ)^2) *
      (incoming i + cap i * (t (i+1) - t i) *
        (eps i + 8 * (Z i * shot + D i)^2)) := by
  rw [mainTerm, start_scaled i, cap_scaled i, scale_dt i hi]
  unfold Q Z eps D shot
  push_cast
  ring

private theorem end_scaled (i : ℕ) :
    4 * (Q : ℝ) * ((row i).d : ℝ) = (4 * (Q:ℝ)^2) * D i := by
  unfold Q D
  push_cast
  ring

theorem step (i : ℕ) (hi : i < 64) :
    Real.exp (mu i * (t (i+1) - t i)) *
      (incoming i + cap i * (t (i+1) - t i) *
        (eps i + 8 * (Z i * shot + D i)^2)) < D i := by
  obtain ⟨_,_,_,_,hm,h⟩ := data i hi
  have h' : (A:ℝ)^64 * (mainTerm i : ℝ) <
      (B i : ℝ)^64 * (4 * (Q:ℝ) * ((row i).d : ℝ)) := by exact_mod_cast h
  have hm' : 0 < (B i:ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hm)
  have hQ : 0 < (Q:ℝ) := by norm_num [Q]
  have hs := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (exp_growth i hi)
      (Nat.cast_nonneg (α := ℝ) (mainTerm i))) h'
  rw [main_scaled i hi, end_scaled i] at hs
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (B i:ℝ)^64 * (4 * (Q:ℝ)^2) by positivity)
  convert hs using 1 <;> ring

end LengthGrowth.RotatingFront.Short.Budget
#print axioms LengthGrowth.RotatingFront.Short.Budget.t_zero
#print axioms LengthGrowth.RotatingFront.Short.Budget.t_last
#print axioms LengthGrowth.RotatingFront.Short.Budget.bounds
#print axioms LengthGrowth.RotatingFront.Short.Budget.step

import CoreTailPoly

/-! Coarse and refined upper signs by shifts from rational endpoints. -/
noncomputable section
namespace ResetSpanCheck.TinyRule

set_option maxHeartbeats 3000000 in
theorem broad2 {u t : ℝ} (hu : 0 ≤ u) (us : u ≤ 530/10000) (ht : 0 ≤ t) :
    0 < q₂ (10000/10000 - u) (4740/1000 + t) := by
  have c2 : 0 < (-2/1)*u + 1 := by
    linarith only [pow_le_pow_left₀ hu us 1]
  have c1 : 0 < (-16/1)*u^2 + (76/25)*u + (87/25) := by
    linarith only [pow_le_pow_left₀ hu us 2, pow_nonneg hu 1]
  have c0 : 0 < (-16/1)*u^3 + (-896/25)*u^2 + (36681/1250)*u + (69/2500) := by
    have g : 0 < (-16/1)*u^2 + (-896/25)*u + (36681/1250) := by
      linarith only [pow_le_pow_left₀ hu us 2, pow_le_pow_left₀ hu us 1]
    linarith only [mul_nonneg hu g.le]
  have E : q₂ (10000/10000 - u) (4740/1000 + t) =
       ((-2/1)*u + 1)*t^2 +
       ((-16/1)*u^2 + (76/25)*u + (87/25))*t +
       ((-16/1)*u^3 + (-896/25)*u^2 + (36681/1250)*u + (69/2500)) := by
    unfold q₂
    ring
  rw [E]
  positivity

set_option maxHeartbeats 3000000 in
theorem broad3 {u t : ℝ} (hu : 0 ≤ u) (us : u ≤ 240/10000) (ht : 0 ≤ t) :
    0 < q₃ (10000/10000 - u) (7760/1000 + t) := by
  have c3 : 0 < (-32/1)*u^3 + 48*u^2 + (-24/1)*u + 3 := by
    linarith only [pow_le_pow_left₀ hu us 3, pow_nonneg hu 2, pow_le_pow_left₀ hu us 1]
  have c2 : 0 < (-576/1)*u^4 + (14976/25)*u^3 + (336/25)*u^2 + (-4668/25)*u + (846/25) := by
    linarith only [pow_le_pow_left₀ hu us 4, pow_nonneg hu 3, pow_nonneg hu 2, pow_le_pow_left₀ hu us 1]
  have c1 : 0 < (-2304/1)*u^5 + (-36288/25)*u^4 + (3723744/625)*u^3 + (-2064216/625)*u^2 + (66108/625)*u + (57024/625) := by
    linarith only [pow_le_pow_left₀ hu us 5, pow_le_pow_left₀ hu us 4, pow_nonneg hu 3, pow_le_pow_left₀ hu us 2, pow_nonneg hu 1]
  have c0 : 0 < (-1536/1)*u^6 + (-274176/25)*u^5 + (7078464/625)*u^4 + (88625312/15625)*u^3 + (-135762168/15625)*u^2 + (29026584/15625)*u + (1752/15625) := by
    have g : 0 < (-1536/1)*u^5 + (-274176/25)*u^4 + (7078464/625)*u^3 + (88625312/15625)*u^2 + (-135762168/15625)*u + (29026584/15625) := by
      linarith only [pow_le_pow_left₀ hu us 5, pow_le_pow_left₀ hu us 4, pow_nonneg hu 3, pow_nonneg hu 2, pow_le_pow_left₀ hu us 1]
    linarith only [mul_nonneg hu g.le]
  have E : q₃ (10000/10000 - u) (7760/1000 + t) =
       ((-32/1)*u^3 + 48*u^2 + (-24/1)*u + 3)*t^3 +
       ((-576/1)*u^4 + (14976/25)*u^3 + (336/25)*u^2 + (-4668/25)*u + (846/25))*t^2 +
       ((-2304/1)*u^5 + (-36288/25)*u^4 + (3723744/625)*u^3 + (-2064216/625)*u^2 + (66108/625)*u + (57024/625))*t +
       ((-1536/1)*u^6 + (-274176/25)*u^5 + (7078464/625)*u^4 + (88625312/15625)*u^3 + (-135762168/15625)*u^2 + (29026584/15625)*u + (1752/15625)) := by
    unfold q₃
    ring
  rw [E]
  positivity

set_option maxHeartbeats 3000000 in
theorem final2 {u t : ℝ} (hu : 0 ≤ u) (us : u ≤ 80/10000) (ht : 0 ≤ t) :
    0 < q₂ (9550/10000 - u) (4360/1000 + t) := by
  have c2 : 0 < (-2/1)*u + (91/100) := by
    linarith only [pow_le_pow_left₀ hu us 1]
  have c1 : 0 < (-16/1)*u^2 + (78/25)*u + (1808/625) := by
    linarith only [pow_le_pow_left₀ hu us 2, pow_nonneg hu 1]
  have c0 : 0 < (-16/1)*u^3 + (-798/25)*u^2 + (62813/2500)*u + (21707/500000) := by
    have g : 0 < (-16/1)*u^2 + (-798/25)*u + (62813/2500) := by
      linarith only [pow_le_pow_left₀ hu us 2, pow_le_pow_left₀ hu us 1]
    linarith only [mul_nonneg hu g.le]
  have E : q₂ (9550/10000 - u) (4360/1000 + t) =
       ((-2/1)*u + (91/100))*t^2 +
       ((-16/1)*u^2 + (78/25)*u + (1808/625))*t +
       ((-16/1)*u^3 + (-798/25)*u^2 + (62813/2500)*u + (21707/500000)) := by
    unfold q₂
    ring
  rw [E]
  positivity

set_option maxHeartbeats 3000000 in
theorem final3 {u t : ℝ} (hu : 0 ≤ u) (us : u ≤ 55/10000) (ht : 0 ≤ t) :
    0 < q₃ (9815/10000 - u) (7370/1000 + t) := by
  have c3 : 0 < (-32/1)*u^3 + (5778/125)*u^2 + (-2782107/125000)*u + (643056347/250000000) := by
    linarith only [pow_le_pow_left₀ hu us 3, pow_nonneg hu 2, pow_le_pow_left₀ hu us 1]
  have c2 : 0 < (-576/1)*u^4 + (74232/125)*u^3 + (-134034/15625)*u^2 + (-9973857639/62500000)*u + (6846125390721/250000000000) := by
    linarith only [pow_le_pow_left₀ hu us 4, pow_nonneg hu 3, pow_le_pow_left₀ hu us 2, pow_le_pow_left₀ hu us 1]
  have c1 : 0 < (-2304/1)*u^5 + (-30384/25)*u^4 + (3371304/625)*u^3 + (-1167814353/390625)*u^2 + (1553500185669/12500000000)*u + (8696095399890207/125000000000000) := by
    linarith only [pow_le_pow_left₀ hu us 5, pow_le_pow_left₀ hu us 4, pow_nonneg hu 3, pow_le_pow_left₀ hu us 2, pow_nonneg hu 1]
  have c0 : 0 < (-1536/1)*u^6 + (-1279872/125)*u^5 + (33952518/3125)*u^4 + (3343953061/781250)*u^3 + (-44918206899669/6250000000)*u^2 + (11870657269770003/7812500000000)*u + (11687831171688413/125000000000000000) := by
    have g : 0 < (-1536/1)*u^5 + (-1279872/125)*u^4 + (33952518/3125)*u^3 + (3343953061/781250)*u^2 + (-44918206899669/6250000000)*u + (11870657269770003/7812500000000) := by
      linarith only [pow_le_pow_left₀ hu us 5, pow_le_pow_left₀ hu us 4, pow_nonneg hu 3, pow_nonneg hu 2, pow_le_pow_left₀ hu us 1]
    linarith only [mul_nonneg hu g.le]
  have E : q₃ (9815/10000 - u) (7370/1000 + t) =
       ((-32/1)*u^3 + (5778/125)*u^2 + (-2782107/125000)*u + (643056347/250000000))*t^3 +
       ((-576/1)*u^4 + (74232/125)*u^3 + (-134034/15625)*u^2 + (-9973857639/62500000)*u + (6846125390721/250000000000))*t^2 +
       ((-2304/1)*u^5 + (-30384/25)*u^4 + (3371304/625)*u^3 + (-1167814353/390625)*u^2 + (1553500185669/12500000000)*u + (8696095399890207/125000000000000))*t +
       ((-1536/1)*u^6 + (-1279872/125)*u^5 + (33952518/3125)*u^4 + (3343953061/781250)*u^3 + (-44918206899669/6250000000)*u^2 + (11870657269770003/7812500000000)*u + (11687831171688413/125000000000000000)) := by
    unfold q₃
    ring
  rw [E]
  positivity

end ResetSpanCheck.TinyRule

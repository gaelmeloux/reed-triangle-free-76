import Cap77SingletonLarge
import Cap79Mean

namespace TriangleFreeTransition.Cap77PositiveTop

open Finset UpperCount PairStar TripleStar
noncomputable section

variable {I : Type*} [DecidableEq I]

private noncomputable def lowerPrice (m lo hi u : ℝ) : ℝ :=
  let r := m+lo
  let d := m+hi/2
  0.07575+0.00368919*(m+u)+0.001237*(m*(r-1)+u*(r-1/2))+
    0.000004*(m*max 0 ((r-1)^2-d+1)+u*max 0 ((r-1/2)^2-d))

/-- The order-two and order-three costs include every mixed payment with both
singleton and nonsingleton rows. -/
private theorem priceFloor (U B : Finset I) (sub : B ⊆ U) (s : I → ℕ)
    (one : ∀ i ∈ B, s i = 1) (wide : ∀ i ∈ U \ B, 2 ≤ s i)
    {lo hi u : ℝ} (mpos : 1 ≤ B.card) (hlo : 0 ≤ lo) (_hu : 0 ≤ u)
    (low : lo ≤ ∑ i ∈ U \ B, 1/(s i:ℝ))
    (high : (∑ i ∈ U \ B, 1/(s i:ℝ)) ≤ hi)
    (marked : u ≤ ∑ i ∈ U \ B, w (s i)/(s i:ℝ)) :
    lowerPrice B.card lo hi u ≤ Cap77NarrowBudget.price U s 0.07575 0.00368919 := by
  let x (i : I) := 1/(s i:ℝ)
  let y (i : I) := w (s i)/(s i:ℝ)
  let r := ∑ i ∈ U, x i
  let d := ∑ i ∈ U, (x i)^2
  let a := (B.card:ℝ)+lo
  let d' := (B.card:ℝ)+hi/2
  have xs (i) (hi : i ∈ B) : x i = 1 := by simp [x,one i hi]
  have ys (i) (hi : i ∈ B) : y i = 1 := by simp [y,one i hi,w]
  have xB : ∑ i ∈ B, x i = B.card := by rw [sum_congr rfl xs]; simp
  have yB : ∑ i ∈ B, y i = B.card := by rw [sum_congr rfl ys]; simp
  have dB : ∑ i ∈ B, (x i)^2 = B.card := by rw [sum_congr rfl (fun i hi => by rw [xs i hi,one_pow])]; simp
  have ym (i) : 0 ≤ y i := div_nonneg (wNonneg _) (Nat.cast_nonneg _)
  have xw (i) (hi : i ∈ U \ B) : 0 ≤ x i ∧ x i ≤ 1/2 := by
    refine ⟨by dsimp [x]; positivity,?_⟩
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast wide i hi)
  have sq := sum_le_sum (s:=U \ B) (fun i hi => show (x i)^2 ≤ x i/2 by
    nlinarith only [mul_nonneg (xw i hi).1 (sub_nonneg.mpr (xw i hi).2)])
  rw [←sum_div] at sq
  have dr : d ≤ d' := by
    dsimp [d,d']; rw [←sum_sdiff (f:=fun i => (x i)^2) sub,dB]
    change (∑ i ∈ U \ B, x i) ≤ hi at high
    linarith only [sq,high]
  have ar : a ≤ r := by
    dsimp [a,r]; rw [←sum_sdiff (f:=x) sub,xB]
    change lo ≤ ∑ i ∈ U \ B, x i at low
    linarith only [low]
  have apos : 1 ≤ a := by
    have mpos' : (1:ℝ) ≤ B.card := by exact_mod_cast mpos
    dsimp [a]; linarith only [hlo,mpos']
  have yp : u ≤ ∑ i ∈ U \ B, y i := marked
  obtain ⟨pairsEq,triplesEq⟩ := Cap77WidthPlanes.orderedIdentities U s
  change pairs U w s = ∑ i ∈ U, y i*(r-x i) at pairsEq
  change triples U w s = ∑ i ∈ U, y i*((r-x i)^2-d+(x i)^2) at triplesEq
  have nestedNonneg (i) (hi : i ∈ U) : 0 ≤ (r-x i)^2-d+(x i)^2 := by
    let V := U.erase i
    have h1 := sum_erase_add U x hi
    have h2 := sum_erase_add U (fun j => (x j)^2) hi
    change (∑ j ∈ V, x j)+x i = r at h1
    change (∑ j ∈ V, (x j)^2)+(x i)^2 = d at h2
    have h3 (j) (_ : j ∈ V) : (x j)^2 ≤ x j*(∑ k ∈ V, x k) := by
      have q := single_le_sum (f:=x) (fun k _ => by dsimp [x]; positivity) ‹j ∈ V›
      simpa [pow_two] using (mul_le_mul_of_nonneg_left q (show 0 ≤ x j by dsimp [x]; positivity))
    have h4 := sum_le_sum h3
    rw [←sum_mul] at h4
    calc
      0 ≤ ((∑ j ∈ V, x j)*(∑ j ∈ V, x j))-(∑ j ∈ V, (x j)^2) := sub_nonneg.mpr h4
      _ = _ := by rw [←h1,←h2]; ring
  have leftCoef (i) (hi : i ∈ B) : max 0 ((a-1)^2-d'+1) ≤ (r-x i)^2-d+(x i)^2 := by
    apply max_le (nestedNonneg i (sub hi))
    have sq' := pow_le_pow_left₀ (show 0 ≤ a-1 by linarith only [apos])
      (sub_le_sub_right ar 1) 2
    rw [xs i hi]
    linarith only [sq',dr]
  have rightCoef (i) (hi : i ∈ U \ B) : max 0 ((a-1/2)^2-d') ≤ (r-x i)^2-d+(x i)^2 := by
    apply max_le (nestedNonneg i (mem_sdiff.mp hi).1)
    have sq' := pow_le_pow_left₀ (show 0 ≤ a-1/2 by linarith only [apos])
      (show a-1/2 ≤ r-x i by linarith only [ar,(xw i hi).2]) 2
    linarith only [sq',dr,sq_nonneg (x i)]
  have splitLower (p : I → ℝ) (A D : ℝ) (Dn : 0 ≤ D)
      (left : ∀ i ∈ B, A ≤ p i) (right : ∀ i ∈ U \ B, D ≤ p i) :
      (B.card:ℝ)*A+u*D ≤ ∑ i ∈ U, y i*p i := by
    have l := sum_le_sum (s:=B) (fun i hi => mul_le_mul_of_nonneg_left (left i hi) (ym i))
    have h := sum_le_sum (s:=U \ B) (fun i hi => mul_le_mul_of_nonneg_left (right i hi) (ym i))
    rw [←sum_mul,yB] at l
    rw [←sum_mul] at h
    rw [←sum_sdiff (f:=fun i => y i*p i) sub]
    linarith only [l,h,mul_le_mul_of_nonneg_right yp Dn]
  have pp := splitLower (fun i => r-x i) (a-1) (a-1/2) (by linarith only [apos])
    (fun i hi => by rw [xs i hi]; linarith only [ar])
    (fun i hi => by linarith only [ar,(xw i hi).2])
  have tt := splitLower (fun i => (r-x i)^2-d+(x i)^2) _ _ (le_max_left _ _) leftCoef rightCoef
  have ff : (B.card:ℝ)+u ≤ Cap77NarrowBudget.first U s := by
    change _ ≤ ∑ i ∈ U, y i
    rw [←sum_sdiff (f:=y) sub,yB]
    linarith only [yp]
  rw [←pairsEq] at pp
  rw [←triplesEq] at tt
  unfold lowerPrice Cap77NarrowBudget.price
  change 0.07575+0.00368919*((B.card:ℝ)+u)+0.001237*((B.card:ℝ)*(a-1)+u*(a-1/2))+
    0.000004*((B.card:ℝ)*max 0 ((a-1)^2-d'+1)+u*max 0 ((a-1/2)^2-d')) ≤ _
  linarith only [ff,pp,tt]

private inductive Chart where
  | above | lowImpossible (line : ℕ) | unit | valid (line prob : ℕ)
  | splitR (left right : Chart) | splitU (left right : Chart)
private def upperPlanes : ℕ → Array (ℕ × ℕ × ℕ)
  | 1 => #[(551306,1652773,1000002), (551309,1652762,1000001), (551321,1652707,999999), (555634,2617118,998797), (558087,1763491,998735), (559419,1611625,998700), (786853,0,992869), (39508717,0,0)]
  | 2 => #[(551306,1652773,1000002), (551309,1652762,1000001), (551321,1652707,999999), (555892,2603416,998765), (558339,1756813,998701), (559628,1610563,998667), (787236,0,992677), (38508950,0,0)]
  | 3 => #[(551306,1652773,1000002), (551309,1652762,1000001), (551321,1652707,999999), (556165,2588956,998731), (558605,1749768,998665), (559848,1609445,998632), (787640,0,992475), (37509197,0,0)]
  | 4 => #[(551306,1652773,1000002), (551309,1652762,1000001), (551321,1652707,999999), (556453,2573675,998695), (558887,1742327,998627), (560080,1608268,998594), (788068,0,992261), (36509457,0,0)]
  | 5 => #[(551306,1652773,1000002), (551309,1652762,1000001), (551321,1652707,999999), (556758,2557509,998657), (559184,1734457,998588), (560325,1607025,998555), (788520,0,992035), (35509733,0,0)]
  | 6 => #[(551306,1652773,1000002), (551309,1652762,1000001), (551321,1652707,999999), (557081,2540380,998617), (559499,1726122,998545), (560584,1605713,998514), (788999,0,991795), (34510027,0,0)]
  | 7 => #[(551306,1652773,1000002), (551309,1652762,1000001), (551321,1652707,999999), (557425,2522162,998574), (559834,1717263,998501), (560858,1604322,998470), (789509,0,991541), (33510337,0,0)]
  | 8 => #[(551306,1652773,1000002), (551309,1652762,1000001), (551321,1652707,999999), (557790,2502804,998528), (560189,1707855,998453), (561148,1602849,998423), (790051,0,991270), (32510668,0,0)]
  | 9 => #[(551306,1652773,1000002), (551309,1652762,1000001), (551321,1652707,999999), (558180,2482155,998479), (560569,1697825,998402), (561457,1601285,998374), (790628,0,990981), (31511021,0,0)]
  | 10 => #[(551306,1652773,1000002), (551309,1652762,1000001), (551321,1652707,999999), (558596,2460080,998427), (560973,1687110,998348), (561785,1599620,998321), (791246,0,990672), (30511397,0,0)]
  | 11 => #[(551306,1652773,1000002), (551309,1652762,1000001), (551321,1652707,999999), (559042,2436458,998371), (561406,1675652,998290), (562134,1597847,998265), (791907,0,990342), (29511801,0,0)]
  | _ => #[]
private def lowerPlanes : Array (ℚ × ℚ) := #[((0/1),(0/1)), ((1179/62500),(-1179/500000)), ((1181/31250),(-2531/500000)), ((30959/500000),(-9083/1000000)), ((90093/1000000),(-7359/500000)), ((143213/1000000),(-13999/500000)), ((141607/500000),(-14933/200000))]
private def chart1 : Chart := 
  .splitR
    (.splitU
      (.splitR
        (.valid 6 16074)
        (.splitU
          (.splitR
            (.splitU (.valid 5 15294) (.valid 5 14903))
            (.splitU
              (.splitR
                (.splitU (.valid 1 14990) (.valid 1 14792))
                (.splitU (.lowImpossible 4) (.splitR (.valid 1 14549) (.valid 1 14310))))
              (.splitR (.valid 5 14410) (.splitU (.valid 1 14121) (.valid 1 13935)))))
          (.splitR
            (.valid 6 14623)
            (.splitU (.splitR (.valid 5 14041) (.valid 5 13577)) (.valid 6 13304)))))
      (.splitR (.above) (.splitU (.splitR (.above) (.valid 6 13304)) (.above))))
    (.splitU
      (.splitR
        (.splitU
          (.splitR
            (.splitU
              (.splitR
                (.splitU
                  (.lowImpossible 4)
                  (.splitR (.splitU (.lowImpossible 4) (.valid 1 14075)) (.lowImpossible 5)))
                (.lowImpossible 5))
              (.splitR
                (.splitU
                  (.splitR
                    (.valid 1 13889)
                    (.splitU (.splitR (.valid 1 13867) (.lowImpossible 5)) (.valid 1 13661)))
                  (.splitR (.valid 1 13706) (.valid 1 13481)))
                (.splitU
                  (.splitR
                    (.splitU (.lowImpossible 5) (.splitR (.valid 1 13548) (.lowImpossible 5)))
                    (.lowImpossible 5))
                  (.splitR
                    (.splitU (.valid 1 13348) (.valid 1 13259))
                    (.splitU
                      (.splitR (.valid 1 13238) (.lowImpossible 5))
                      (.splitR (.valid 1 13150) (.valid 1 13041)))))))
            (.lowImpossible 5))
          (.splitR
            (.splitU
              (.splitR
                (.splitU (.valid 1 13303) (.valid 5 13128))
                (.splitU
                  (.splitR (.valid 1 13084) (.splitU (.valid 1 12955) (.valid 1 12869)))
                  (.valid 1 12699)))
              (.splitR (.valid 5 12792) (.splitU (.valid 1 12531) (.valid 5 12369))))
            (.splitU
              (.splitR
                (.splitU
                  (.splitR
                    (.splitU (.splitR (.valid 1 12848) (.valid 1 12742)) (.valid 1 12658))
                    (.splitU (.lowImpossible 5) (.splitR (.valid 1 12553) (.valid 1 12450))))
                  (.splitR (.valid 1 12490) (.splitU (.valid 1 12367) (.valid 1 12285))))
                (.splitU
                  (.lowImpossible 6)
                  (.splitR
                    (.splitU (.splitR (.valid 1 12265) (.lowImpossible 6)) (.valid 1 12083))
                    (.lowImpossible 6))))
              (.splitR
                (.splitU (.splitR (.valid 1 12325) (.valid 1 12123)) (.valid 1 11963))
                (.splitU
                  (.splitR (.valid 1 11924) (.splitU (.valid 1 11806) (.valid 1 11728)))
                  (.splitR (.valid 1 11766) (.valid 1 11573)))))))
        (.splitU
          (.lowImpossible 6)
          (.splitR
            (.splitU
              (.lowImpossible 6)
              (.splitR
                (.splitU (.lowImpossible 6) (.splitR (.valid 1 11383) (.lowImpossible 6)))
                (.lowImpossible 6)))
            (.lowImpossible 6))))
      (.splitR
        (.splitU
          (.splitR
            (.splitU (.splitR (.valid 6 12689) (.valid 6 12103)) (.valid 6 12103))
            (.splitU
              (.splitR (.valid 5 11654) (.splitU (.valid 1 11420) (.valid 1 11269)))
              (.splitR (.valid 6 11544) (.valid 6 11011))))
          (.splitR (.above) (.valid 6 11011)))
        (.splitU
          (.splitR
            (.splitU
              (.splitR
                (.splitU (.splitR (.valid 1 11232) (.valid 1 11048)) (.valid 1 10902))
                (.splitU (.lowImpossible 6) (.splitR (.valid 1 10723) (.lowImpossible 6))))
              (.splitR (.valid 5 10617) (.splitU (.valid 1 10407) (.valid 1 10270))))
            (.splitU
              (.lowImpossible 6)
              (.splitR (.splitU (.lowImpossible 6) (.valid 1 9935)) (.lowImpossible 6))))
          (.splitR
            (.splitU (.splitR (.valid 6 10502) (.valid 6 10017)) (.valid 6 10017))
            (.splitU (.splitR (.valid 1 9674) (.valid 1 9359)) (.splitR (.valid 6 9555) (.valid 1 9113)))))))

private def chart2 : Chart := 
  .splitR
    (.splitU
      (.splitR
        (.splitU (.splitR (.valid 6 17232) (.valid 6 15658)) (.valid 6 15658))
        (.splitU
          (.splitR
            (.splitU (.valid 5 14885) (.valid 5 14499))
            (.splitU
              (.splitR (.valid 1 14390) (.splitU (.lowImpossible 4) (.valid 1 13916)))
              (.splitR (.valid 5 14014) (.valid 1 13546))))
          (.splitR
            (.valid 6 14227)
            (.splitU (.splitR (.valid 5 13651) (.valid 5 13194)) (.valid 6 12927)))))
      (.splitR (.above) (.splitU (.splitR (.above) (.valid 6 12927)) (.above))))
    (.splitU
      (.splitR
        (.splitU
          (.splitR
            (.splitU
              (.splitR (.splitU (.lowImpossible 4) (.valid 1 13456)) (.lowImpossible 5))
              (.splitR
                (.splitU (.valid 1 13276) (.valid 1 13099))
                (.splitU (.splitR (.valid 1 13056) (.lowImpossible 5)) (.valid 1 12667))))
            (.lowImpossible 5))
          (.splitR
            (.splitU
              (.splitR (.valid 5 12752) (.splitU (.valid 1 12497) (.valid 1 12330)))
              (.splitR (.valid 5 12422) (.valid 5 12006)))
            (.splitU
              (.splitR
                (.splitU (.valid 1 12085) (.valid 1 11923))
                (.splitU (.lowImpossible 6) (.splitR (.valid 1 11725) (.lowImpossible 6))))
              (.splitR (.valid 1 11606) (.splitU (.valid 1 11376) (.valid 1 11223))))))
        (.splitU
          (.lowImpossible 6)
          (.splitR
            (.splitU
              (.lowImpossible 6)
              (.splitR (.splitU (.lowImpossible 6) (.valid 1 10853)) (.lowImpossible 6)))
            (.lowImpossible 6))))
      (.splitR
        (.splitU
          (.splitR
            (.valid 6 11746)
            (.splitU (.splitR (.valid 5 11303) (.valid 1 10925)) (.valid 6 10673)))
          (.splitR (.above) (.valid 6 10673)))
        (.splitU
          (.splitR
            (.splitU
              (.splitR (.valid 1 10565) (.splitU (.lowImpossible 6) (.valid 1 10216)))
              (.splitR (.valid 5 10285) (.valid 1 9945)))
            (.splitU (.lowImpossible 6) (.splitR (.valid 1 9617) (.lowImpossible 6))))
          (.splitR (.valid 6 9698) (.splitU (.splitR (.valid 1 9361) (.valid 1 9052)) (.valid 1 8812))))))

private def chart3 : Chart := 
  .splitR
    (.splitU
      (.splitR
        (.splitU (.splitR (.valid 6 16785) (.valid 6 15231)) (.splitR (.above) (.valid 6 15231)))
        (.splitU
          (.splitR
            (.splitU (.valid 5 14465) (.valid 5 14086))
            (.splitU
              (.splitR (.valid 1 13978) (.valid 1 13511))
              (.splitR (.valid 5 13608) (.valid 1 13148))))
          (.splitR (.valid 6 13821) (.splitU (.valid 5 12802) (.valid 6 12542)))))
      (.splitR (.above) (.splitU (.splitR (.above) (.valid 6 12542)) (.above))))
    (.splitU
      (.splitR
        (.splitU
          (.splitR
            (.splitU
              (.splitR (.splitU (.lowImpossible 4) (.valid 1 13060)) (.lowImpossible 5))
              (.splitR (.valid 1 12708) (.valid 1 12283)))
            (.lowImpossible 5))
          (.splitR
            (.splitU
              (.splitR (.valid 5 12367) (.valid 1 11953))
              (.splitR (.valid 5 12043) (.valid 5 11634)))
            (.splitU
              (.splitR (.valid 1 11553) (.splitU (.lowImpossible 6) (.valid 1 11167)))
              (.splitR (.valid 1 11242) (.valid 1 10867)))))
        (.splitU
          (.lowImpossible 6)
          (.splitR
            (.splitU (.lowImpossible 6) (.splitR (.valid 1 10503) (.lowImpossible 6)))
            (.lowImpossible 6))))
      (.splitR
        (.splitU
          (.splitR
            (.valid 6 11381)
            (.splitU (.splitR (.valid 5 10945) (.valid 1 10574)) (.valid 6 10328)))
          (.splitR (.above) (.valid 6 10328)))
        (.splitU
          (.splitR
            (.splitU (.splitR (.valid 1 10221) (.valid 1 9879)) (.valid 1 9613))
            (.splitU (.lowImpossible 6) (.splitR (.valid 1 9292) (.lowImpossible 6))))
          (.splitR (.valid 6 9372) (.splitU (.valid 1 8740) (.valid 1 8504))))))

private def chart4 : Chart := 
  .splitR
    (.splitU
      (.splitR
        (.splitU (.splitR (.valid 6 16325) (.valid 6 14793)) (.splitR (.above) (.valid 6 14793)))
        (.splitU
          (.splitR
            (.splitU (.valid 5 14035) (.valid 5 13663))
            (.splitU (.splitR (.valid 1 13556) (.valid 1 13097)) (.valid 1 12740)))
          (.splitR (.valid 6 13405) (.splitU (.valid 5 12400) (.valid 6 12148)))))
      (.splitR (.above) (.splitU (.splitR (.above) (.valid 6 12148)) (.above))))
    (.splitU
      (.splitR
        (.splitU
          (.splitR
            (.splitU
              (.splitR (.valid 1 12654) (.lowImpossible 5))
              (.splitR (.valid 1 12308) (.valid 1 11891)))
            (.lowImpossible 5))
          (.splitR
            (.splitU (.splitR (.valid 5 11974) (.valid 1 11567)) (.valid 5 11255))
            (.splitU
              (.splitR (.valid 1 11175) (.valid 1 10797))
              (.splitR (.valid 1 10870) (.valid 1 10502)))))
        (.splitU
          (.lowImpossible 6)
          (.splitR
            (.splitU (.lowImpossible 6) (.splitR (.valid 1 10146) (.lowImpossible 6)))
            (.lowImpossible 6))))
      (.splitR
        (.splitU
          (.splitR (.valid 6 11008) (.splitU (.valid 1 10216) (.valid 6 9975)))
          (.splitR (.above) (.valid 6 9975)))
        (.splitU
          (.splitR
            (.splitU (.splitR (.valid 1 9870) (.valid 1 9535)) (.valid 1 9275))
            (.splitU (.lowImpossible 6) (.valid 1 8657)))
          (.splitR (.valid 6 9040) (.splitU (.valid 1 8421) (.valid 5 8191))))))

private def chart5 : Chart := 
  .splitR
    (.splitU
      (.splitR
        (.splitU
          (.splitR (.valid 6 15853) (.splitU (.valid 5 14595) (.valid 6 14344)))
          (.splitR (.above) (.valid 6 14344)))
        (.splitU
          (.splitR
            (.splitU (.valid 5 13595) (.valid 5 13229))
            (.splitU (.splitR (.valid 1 13124) (.valid 1 12673)) (.valid 1 12323)))
          (.splitR (.valid 6 12980) (.splitU (.valid 5 11990) (.valid 6 11745)))))
      (.splitR (.above) (.splitU (.splitR (.above) (.valid 6 11745)) (.above))))
    (.splitU
      (.splitR
        (.splitU
          (.splitR
            (.splitU
              (.splitR (.valid 1 12238) (.lowImpossible 5))
              (.splitR (.valid 1 11899) (.valid 1 11491)))
            (.lowImpossible 5))
          (.splitR
            (.splitU (.splitR (.valid 5 11571) (.valid 1 11173)) (.valid 5 10867))
            (.splitU
              (.splitR (.valid 1 10789) (.valid 1 10418))
              (.splitR (.valid 1 10490) (.valid 1 10130)))))
        (.splitU
          (.lowImpossible 6)
          (.splitR
            (.splitU (.lowImpossible 6) (.splitR (.valid 1 9782) (.lowImpossible 6)))
            (.lowImpossible 6))))
      (.splitR
        (.splitU
          (.splitR (.valid 6 10627) (.splitU (.valid 1 9850) (.valid 6 9616)))
          (.splitR (.above) (.valid 6 9616)))
        (.splitU
          (.splitR
            (.splitU (.valid 1 9185) (.valid 1 8931))
            (.splitU (.lowImpossible 6) (.valid 1 8328)))
          (.splitR (.valid 6 8701) (.valid 1 7873)))))

private def chart6 : Chart := 
  .splitR
    (.splitU
      (.splitR
        (.splitU
          (.splitR (.valid 6 15368) (.splitU (.valid 5 14126) (.valid 6 13884)))
          (.splitR (.above) (.valid 6 13884)))
        (.splitU
          (.splitR
            (.splitU (.valid 5 13143) (.splitR (.valid 5 13254) (.valid 5 12784)))
            (.splitU
              (.splitR (.valid 1 12681) (.valid 1 12239))
              (.splitR (.valid 5 12331) (.valid 1 11896))))
          (.splitR
            (.valid 6 12543)
            (.splitU (.splitR (.valid 5 11995) (.valid 5 11570)) (.valid 6 11332)))))
      (.splitR (.above) (.splitU (.splitR (.above) (.valid 6 11332)) (.above))))
    (.splitU
      (.splitR
        (.splitU
          (.splitR
            (.splitU
              (.splitR (.valid 1 11813) (.lowImpossible 5))
              (.splitR (.valid 1 11481) (.valid 1 11081)))
            (.lowImpossible 5))
          (.splitR
            (.splitU
              (.splitR (.valid 5 11160) (.valid 1 10770))
              (.splitR (.valid 5 10856) (.valid 5 10471)))
            (.splitU
              (.splitR (.valid 1 10395) (.valid 1 10032))
              (.splitR (.valid 1 10103) (.valid 1 9751)))))
        (.splitU
          (.lowImpossible 6)
          (.splitR
            (.splitU (.lowImpossible 6) (.splitR (.valid 1 9411) (.lowImpossible 6)))
            (.lowImpossible 6))))
      (.splitR
        (.splitU
          (.splitR (.valid 6 10238) (.splitU (.valid 1 9477) (.valid 6 9250)))
          (.splitR (.above) (.valid 6 9250)))
        (.splitU
          (.splitR
            (.splitU (.valid 1 8828) (.valid 1 8580))
            (.splitU (.lowImpossible 6) (.valid 1 7992)))
          (.splitR (.valid 6 8357) (.valid 6 7550)))))

private def chart7 : Chart := 
  .splitR
    (.splitU
      (.splitR
        (.splitU
          (.splitR
            (.splitU (.splitR (.valid 6 15657) (.valid 6 14870)) (.valid 6 14870))
            (.splitU
              (.splitR (.valid 5 14154) (.valid 5 13645))
              (.splitR (.valid 6 14122) (.valid 6 13412))))
          (.splitR (.above) (.valid 6 13412)))
        (.splitU
          (.splitR
            (.splitU
              (.splitR (.valid 5 13154) (.valid 5 12680))
              (.splitR (.valid 5 12789) (.valid 5 12329)))
            (.splitU
              (.splitR (.valid 1 12228) (.valid 1 11795))
              (.splitR (.valid 5 11886) (.valid 1 11459))))
          (.splitR
            (.splitU (.splitR (.valid 6 12737) (.valid 6 12097)) (.valid 6 12097))
            (.splitU
              (.splitR (.valid 5 11557) (.valid 5 11141))
              (.splitR (.valid 6 11489) (.valid 6 10911))))))
      (.splitR (.above) (.splitU (.splitR (.above) (.valid 6 10911)) (.above))))
    (.splitU
      (.splitR
        (.splitU
          (.splitR
            (.splitU
              (.splitR (.valid 1 11378) (.lowImpossible 5))
              (.splitR (.valid 1 11054) (.valid 1 10662)))
            (.lowImpossible 5))
          (.splitR
            (.splitU
              (.splitR (.valid 5 10740) (.valid 1 10358))
              (.splitR (.valid 5 10443) (.valid 5 10067)))
            (.splitU (.splitR (.valid 1 9992) (.valid 1 9638)) (.splitR (.valid 1 9707) (.valid 1 9364)))))
        (.splitU
          (.lowImpossible 6)
          (.splitR
            (.splitU (.lowImpossible 6) (.splitR (.valid 1 9032) (.lowImpossible 6)))
            (.lowImpossible 6))))
      (.splitR
        (.splitU
          (.splitR
            (.splitU (.splitR (.valid 6 10362) (.valid 6 9841)) (.valid 6 9841))
            (.splitU (.splitR (.valid 5 9436) (.valid 1 9097)) (.valid 6 8877)))
          (.splitR (.above) (.valid 6 8877)))
        (.splitU
          (.splitR
            (.splitU (.valid 1 8464) (.valid 1 8223))
            (.splitU (.lowImpossible 6) (.valid 1 7651)))
          (.splitR (.valid 6 8006) (.valid 1 7221)))))

private def chart8 : Chart := 
  .splitR
    (.splitU
      (.splitR
        (.splitU
          (.splitR
            (.splitU (.splitR (.valid 7 15132) (.valid 6 14358)) (.splitR (.above) (.valid 6 14358)))
            (.splitU
              (.splitR (.valid 5 13650) (.valid 5 13151))
              (.splitR (.valid 6 13624) (.valid 6 12928))))
          (.splitR (.above) (.splitU (.splitR (.above) (.valid 6 12928)) (.above))))
        (.splitU
          (.splitR
            (.splitU
              (.splitR (.valid 5 12670) (.valid 5 12207))
              (.splitR (.valid 5 12314) (.valid 5 11864)))
            (.splitU
              (.splitR (.valid 1 11764) (.valid 1 11341))
              (.splitR (.valid 5 11430) (.valid 1 11013))))
          (.splitR
            (.splitU (.splitR (.valid 6 12267) (.valid 6 11640)) (.valid 6 11640))
            (.splitU
              (.splitR (.valid 5 11108) (.valid 5 10702))
              (.splitR (.valid 6 11045) (.valid 6 10481))))))
      (.splitR (.above) (.splitU (.splitR (.above) (.valid 6 10481)) (.above))))
    (.splitU
      (.splitR
        (.splitU
          (.splitR
            (.splitU
              (.splitR (.valid 1 10933) (.lowImpossible 5))
              (.splitR (.valid 1 10617) (.valid 1 10235)))
            (.lowImpossible 5))
          (.splitR
            (.splitU
              (.splitR (.valid 5 10311) (.valid 1 9939))
              (.splitR (.valid 5 10021) (.valid 5 9654)))
            (.splitU (.splitR (.valid 1 9581) (.valid 1 9237)) (.splitR (.valid 1 9304) (.valid 1 8969)))))
        (.splitU
          (.lowImpossible 6)
          (.splitR
            (.splitU (.lowImpossible 6) (.splitR (.valid 1 8647) (.lowImpossible 6)))
            (.lowImpossible 6))))
      (.splitR
        (.splitU
          (.splitR
            (.splitU (.splitR (.valid 6 9945) (.valid 6 9437)) (.valid 6 9437))
            (.splitU (.splitR (.valid 5 9040) (.valid 1 8710)) (.splitR (.valid 6 8954) (.valid 6 8497))))
          (.splitR (.above) (.valid 6 8497)))
        (.splitU
          (.splitR
            (.splitU (.valid 1 8095) (.valid 1 7860))
            (.splitU (.lowImpossible 6) (.valid 1 7305)))
          (.splitR (.valid 6 7650) (.valid 1 6888)))))

private def chart9 : Chart := 
  .splitR
    (.splitU
      (.splitR
        (.splitU
          (.splitR
            (.splitU (.splitR (.valid 7 15603) (.valid 6 13834)) (.splitR (.above) (.valid 6 13834)))
            (.splitU
              (.splitR
                (.splitU (.valid 5 13326) (.valid 5 13134))
                (.splitU (.valid 5 12830) (.valid 5 12645)))
              (.splitR (.valid 6 13114) (.valid 6 12432))))
          (.splitR (.above) (.splitU (.splitR (.above) (.valid 6 12432)) (.above))))
        (.splitU
          (.splitR
            (.splitU
              (.splitR (.valid 5 12175) (.valid 5 11722))
              (.splitR (.splitU (.valid 5 12000) (.valid 5 11827)) (.valid 5 11387)))
            (.splitU
              (.splitR (.valid 1 11289) (.valid 1 10877))
              (.splitR (.valid 5 10963) (.valid 1 10556))))
          (.splitR
            (.splitU (.splitR (.valid 6 11786) (.valid 6 11173)) (.splitR (.above) (.valid 6 11173)))
            (.splitU
              (.splitR (.valid 5 10650) (.valid 5 10254))
              (.splitR (.valid 6 10592) (.valid 6 10041))))))
      (.splitR
        (.above)
        (.splitU (.splitR (.above) (.splitU (.splitR (.above) (.valid 6 10041)) (.above))) (.above))))
    (.splitU
      (.splitR
        (.splitU
          (.splitR
            (.splitU
              (.splitR (.valid 1 10479) (.lowImpossible 5))
              (.splitR (.valid 1 10171) (.valid 1 9799)))
            (.lowImpossible 5))
          (.splitR
            (.splitU (.splitR (.valid 5 9872) (.valid 1 9510)) (.splitR (.valid 5 9591) (.valid 5 9234)))
            (.splitU (.splitR (.valid 1 9163) (.valid 1 8828)) (.splitR (.valid 1 8893) (.valid 1 8568)))))
        (.splitU
          (.lowImpossible 6)
          (.splitR
            (.splitU (.lowImpossible 6) (.splitR (.valid 1 8255) (.lowImpossible 6)))
            (.lowImpossible 6))))
      (.splitR
        (.splitU
          (.splitR
            (.splitU (.splitR (.valid 6 9519) (.valid 6 9024)) (.valid 6 9024))
            (.splitU (.splitR (.valid 5 8636) (.valid 1 8315)) (.splitR (.valid 6 8555) (.valid 6 8110))))
          (.splitR (.above) (.valid 6 8110)))
        (.splitU
          (.splitR
            (.splitU (.splitR (.valid 1 8011) (.valid 1 7719)) (.valid 1 7491))
            (.splitU (.lowImpossible 6) (.valid 1 6954)))
          (.splitR (.valid 6 7288) (.valid 1 6550)))))

private def chart10 : Chart := 
  .splitR
    (.splitU
      (.splitR
        (.splitU
          (.splitR
            (.splitU
              (.splitR
                (.valid 7 16088)
                (.splitU
                  (.splitR (.valid 6 13662) (.valid 6 13296))
                  (.splitR (.valid 6 13662) (.valid 6 13296))))
              (.splitR (.above) (.valid 6 13296)))
            (.splitU
              (.splitR
                (.splitU
                  (.splitR (.valid 5 13041) (.valid 5 12792))
                  (.splitR (.valid 6 12939) (.valid 5 12605)))
                (.splitU
                  (.splitR (.valid 5 12547) (.valid 5 12307))
                  (.splitR (.valid 5 12364) (.valid 5 12127))))
              (.splitR
                (.splitU (.splitR (.valid 6 12939) (.valid 6 12592)) (.valid 6 12592))
                (.splitU
                  (.splitR (.valid 6 12254) (.valid 5 11950))
                  (.splitR (.valid 6 12254) (.valid 6 11925))))))
          (.splitR (.above) (.splitU (.splitR (.above) (.valid 6 11925)) (.above))))
        (.splitU
          (.splitR
            (.splitU
              (.splitR
                (.splitU (.valid 5 11841) (.splitR (.valid 5 11895) (.valid 5 11668)))
                (.splitU (.valid 1 11394) (.valid 5 11226)))
              (.splitR
                (.splitU
                  (.splitR (.valid 5 11721) (.valid 5 11497))
                  (.splitR (.valid 6 11605) (.valid 5 11329)))
                (.splitU
                  (.splitR (.valid 5 11277) (.valid 5 11062))
                  (.splitR (.valid 5 11113) (.valid 5 10900)))))
            (.splitU
              (.splitR
                (.splitU (.valid 1 10970) (.valid 1 10804))
                (.splitU (.lowImpossible 4) (.valid 1 10403)))
              (.splitR
                (.splitU (.valid 5 10643) (.valid 5 10487))
                (.splitU (.valid 1 10245) (.valid 1 10091)))))
          (.splitR
            (.splitU
              (.splitR
                (.splitU (.splitR (.valid 6 11605) (.valid 6 11294)) (.valid 6 11294))
                (.splitU (.splitR (.valid 6 10991) (.valid 5 10741)) (.valid 6 10696)))
              (.splitR (.above) (.valid 6 10696)))
            (.splitU
              (.splitR
                (.splitU
                  (.splitR (.valid 5 10535) (.valid 5 10334))
                  (.splitR (.valid 6 10409) (.valid 5 10183)))
                (.splitU (.valid 5 9942) (.valid 5 9797)))
              (.splitR (.valid 6 10129) (.splitU (.valid 5 9654) (.valid 6 9593)))))))
      (.splitR
        (.above)
        (.splitU (.splitR (.above) (.splitU (.splitR (.above) (.valid 6 9593)) (.above))) (.above))))
    (.splitU
      (.splitR
        (.splitU
          (.splitR
            (.splitU
              (.splitR (.splitU (.lowImpossible 4) (.valid 1 10016)) (.lowImpossible 5))
              (.splitR (.splitU (.valid 1 9864) (.valid 1 9715)) (.valid 1 9354)))
            (.lowImpossible 5))
          (.splitR
            (.splitU
              (.splitR (.splitU (.valid 1 9569) (.valid 5 9426)) (.valid 1 9074))
              (.splitR
                (.splitU (.valid 5 9288) (.valid 5 9152))
                (.splitU (.valid 1 8937) (.valid 5 8805))))
            (.splitU (.splitR (.valid 1 8736) (.valid 1 8411)) (.splitR (.valid 1 8474) (.valid 1 8159)))))
        (.splitU
          (.lowImpossible 6)
          (.splitR
            (.splitU (.lowImpossible 6) (.splitR (.valid 1 7856) (.lowImpossible 6)))
            (.lowImpossible 6))))
      (.splitR
        (.splitU
          (.splitR
            (.splitU (.splitR (.valid 6 9085) (.valid 6 8604)) (.splitR (.above) (.valid 6 8604)))
            (.splitU (.splitR (.valid 5 8226) (.valid 1 7915)) (.splitR (.valid 6 8148) (.valid 6 7717))))
          (.splitR (.above) (.valid 6 7717)))
        (.splitU
          (.splitR
            (.splitU (.splitR (.valid 1 7620) (.valid 1 7337)) (.splitR (.valid 5 7393) (.valid 1 7117)))
            (.splitU (.lowImpossible 6) (.valid 1 6597)))
          (.splitR (.valid 6 6921) (.valid 1 6208)))))

private def chart11 : Chart := 
  .splitR
    (.splitU
      (.splitR
        (.splitU
          (.splitR
            (.splitU
              (.splitR
                (.valid 7 16587)
                (.splitU
                  (.splitR
                    (.splitU
                      (.splitR (.valid 6 13285) (.valid 6 13102))
                      (.splitR (.valid 6 13285) (.valid 6 13102)))
                    (.splitU
                      (.splitR (.valid 5 12959) (.valid 5 12832))
                      (.splitR (.valid 6 12922) (.valid 6 12744))))
                  (.splitR
                    (.splitU (.splitR (.valid 6 13285) (.valid 6 13102)) (.valid 6 13102))
                    (.splitU
                      (.splitR (.valid 6 12922) (.valid 6 12744))
                      (.splitR (.valid 6 12922) (.valid 6 12744))))))
              (.splitR (.above) (.splitU (.splitR (.above) (.valid 6 12744)) (.above))))
            (.splitU
              (.splitR
                (.splitU
                  (.splitR
                    (.splitU
                      (.splitR (.valid 5 12707) (.valid 5 12582))
                      (.splitR (.valid 5 12612) (.valid 5 12488)))
                    (.splitU
                      (.splitR (.valid 5 12459) (.valid 5 12337))
                      (.splitR (.valid 5 12366) (.valid 5 12245))))
                  (.splitR
                    (.splitU
                      (.splitR (.valid 6 12568) (.valid 5 12395))
                      (.splitR (.valid 6 12568) (.valid 6 12395)))
                    (.splitU
                      (.splitR (.valid 5 12274) (.valid 5 12154))
                      (.splitR (.valid 6 12224) (.valid 5 12063)))))
                (.splitU
                  (.splitR
                    (.splitU (.valid 5 12096) (.valid 5 12006))
                    (.splitU (.valid 5 11861) (.valid 5 11772)))
                  (.splitR
                    (.splitU
                      (.splitR (.valid 5 12034) (.valid 5 11917))
                      (.splitR (.valid 5 11945) (.valid 5 11828)))
                    (.splitU (.valid 5 11684) (.splitR (.valid 5 11712) (.valid 5 11597))))))
              (.splitR
                (.splitU
                  (.splitR
                    (.splitU (.splitR (.valid 6 12568) (.valid 6 12395)) (.valid 6 12395))
                    (.splitU (.splitR (.valid 6 12224) (.valid 6 12056)) (.valid 6 12056)))
                  (.splitR (.above) (.valid 6 12056)))
                (.splitU
                  (.splitR
                    (.splitU
                      (.splitR (.valid 6 11890) (.valid 5 11739))
                      (.splitR (.valid 6 11890) (.valid 6 11726)))
                    (.splitU
                      (.splitR (.valid 5 11624) (.valid 5 11510))
                      (.splitR (.valid 6 11565) (.valid 5 11425))))
                  (.splitR
                    (.valid 6 11726)
                    (.splitU (.splitR (.valid 6 11565) (.valid 6 11406)) (.valid 6 11406)))))))
          (.splitR
            (.above)
            (.splitU (.splitR (.above) (.splitU (.splitR (.above) (.valid 6 11406)) (.above))) (.above))))
        (.splitU
          (.splitR
            (.splitU
              (.splitR
                (.splitU
                  (.splitR (.valid 5 11543) (.valid 5 11318))
                  (.splitR
                    (.splitU (.valid 5 11456) (.valid 5 11371))
                    (.splitU (.valid 5 11233) (.valid 5 11149))))
                (.splitU
                  (.splitR (.valid 5 11097) (.valid 1 10882))
                  (.splitR (.valid 5 10932) (.valid 5 10719))))
              (.splitR
                (.splitU
                  (.splitR
                    (.splitU
                      (.splitR (.valid 5 11398) (.valid 5 11286))
                      (.splitR (.valid 5 11313) (.valid 5 11202)))
                    (.splitU (.valid 5 11066) (.valid 5 10983)))
                  (.splitR
                    (.splitU
                      (.splitR (.valid 6 11248) (.valid 5 11118))
                      (.splitR (.valid 6 11248) (.valid 6 11094)))
                    (.splitU
                      (.splitR (.valid 5 11009) (.valid 5 10901))
                      (.splitR (.valid 6 10941) (.valid 5 10820)))))
                (.splitU
                  (.splitR (.splitU (.valid 5 10850) (.valid 5 10769)) (.valid 5 10559))
                  (.splitR
                    (.splitU (.valid 5 10689) (.valid 5 10609))
                    (.splitU (.valid 5 10481) (.valid 5 10402))))))
            (.splitU
              (.splitR
                (.splitU
                  (.splitR (.valid 1 10674) (.valid 1 10470))
                  (.splitR (.valid 2 10510) (.valid 1 10309)))
                (.splitU (.lowImpossible 4) (.splitR (.valid 1 10112) (.valid 1 9918))))
              (.splitR
                (.splitU
                  (.splitR (.valid 5 10354) (.valid 5 10152))
                  (.splitR (.valid 5 10200) (.valid 5 10001)))
                (.splitU
                  (.splitR (.valid 1 9956) (.valid 1 9766))
                  (.splitR (.valid 5 9806) (.valid 1 9616))))))
          (.splitR
            (.splitU
              (.splitR
                (.splitU (.splitR (.valid 6 11094) (.valid 6 10790)) (.splitR (.above) (.valid 6 10790)))
                (.splitU
                  (.splitR
                    (.splitU (.splitR (.valid 6 10642) (.valid 5 10530)) (.valid 6 10495))
                    (.splitU (.valid 5 10325) (.valid 5 10248)))
                  (.splitR (.valid 6 10495) (.valid 6 10208))))
              (.splitR (.above) (.splitU (.splitR (.above) (.valid 6 10208)) (.above))))
            (.splitU
              (.splitR
                (.splitU
                  (.splitR (.splitU (.valid 5 10123) (.valid 5 10048)) (.valid 5 9852))
                  (.splitR
                    (.splitU (.valid 5 9973) (.valid 6 9929))
                    (.splitU (.valid 5 9778) (.valid 5 9705))))
                (.splitU
                  (.splitR (.valid 5 9660) (.valid 5 9472))
                  (.splitR (.valid 5 9516) (.valid 5 9331))))
              (.splitR
                (.splitU (.splitR (.valid 6 9929) (.valid 6 9657)) (.splitR (.above) (.valid 6 9657)))
                (.splitU
                  (.splitR (.valid 6 9393) (.valid 5 9192))
                  (.splitR (.valid 6 9393) (.valid 6 9136))))))))
      (.splitR
        (.above)
        (.splitU (.splitR (.above) (.splitU (.splitR (.above) (.valid 6 9136)) (.above))) (.above))))
    (.splitU
      (.splitR
        (.splitU
          (.splitR
            (.splitU
              (.splitR
                (.splitU (.lowImpossible 4) (.splitR (.valid 1 9729) (.lowImpossible 5)))
                (.lowImpossible 5))
              (.splitR
                (.splitU
                  (.splitR (.valid 1 9579) (.valid 1 9396))
                  (.splitR (.valid 1 9432) (.valid 1 9251)))
                (.splitU (.valid 1 9040) (.valid 1 8901))))
            (.lowImpossible 5))
          (.splitR
            (.splitU
              (.splitR
                (.splitU
                  (.splitR (.valid 5 9287) (.valid 1 9109))
                  (.splitR (.valid 5 9149) (.valid 5 8970)))
                (.splitU (.valid 1 8764) (.splitR (.valid 1 8797) (.valid 1 8629))))
              (.splitR
                (.splitU
                  (.splitR (.valid 5 9013) (.valid 5 8837))
                  (.splitR (.valid 6 8886) (.valid 5 8706)))
                (.splitU
                  (.splitR (.valid 5 8665) (.valid 1 8497))
                  (.splitR (.valid 5 8536) (.valid 5 8369)))))
            (.splitU
              (.splitR (.splitU (.valid 1 8432) (.valid 1 8302)) (.valid 1 7988))
              (.splitR (.splitU (.valid 1 8175) (.valid 1 8049)) (.valid 1 7744)))))
        (.splitU
          (.lowImpossible 6)
          (.splitR
            (.splitU (.lowImpossible 6) (.splitR (.valid 1 7451) (.lowImpossible 6)))
            (.lowImpossible 6))))
      (.splitR
        (.splitU
          (.splitR
            (.splitU
              (.splitR
                (.splitU (.splitR (.valid 6 8886) (.valid 6 8643)) (.valid 6 8643))
                (.splitU (.splitR (.valid 5 8409) (.valid 5 8245)) (.valid 6 8177)))
              (.splitR (.above) (.valid 6 8177)))
            (.splitU
              (.splitR (.splitU (.valid 5 7927) (.valid 5 7809)) (.valid 1 7508))
              (.splitR (.valid 6 7735) (.valid 6 7318))))
          (.splitR (.above) (.splitU (.splitR (.above) (.valid 6 7318)) (.above))))
        (.splitU
          (.splitR
            (.splitU (.splitR (.valid 1 7223) (.valid 1 6950)) (.splitR (.valid 5 7004) (.valid 1 6737)))
            (.splitU (.lowImpossible 6) (.valid 1 6237)))
          (.splitR
            (.splitU (.splitR (.valid 6 6923) (.valid 6 6550)) (.valid 6 6550))
            (.splitU (.valid 1 6046) (.valid 1 5862))))))

open Cap77WidthChart (Box Inside rowTicks scale markNat)

/-- The chart endpoints are in reciprocal width and first-mark units on the
nonsingleton rows. -/
private def initial (m : ℕ) : Box :=
  ⟨0,(76-m:ℕ)/2,0,(133884/1000000)*(76-m:ℕ)/2⟩

private def xq (k : ℕ) : ℚ := 1/(k+2:ℕ)
private def yq (k : ℕ) : ℚ := (markNat (k+2):ℚ)*xq k/1000000
private def cq (n k : ℕ) : ℚ := (min n (k+2):ℕ)*(rowTicks[k]!).logCostHi/scale/(k+2:ℕ)

private def aq (p : ℕ × ℕ × ℕ) : ℚ := (p.1:ℚ)/1000000
private def bq (p : ℕ × ℕ × ℕ) : ℚ := (p.2.1:ℚ)/1000000
private def dq (p : ℕ × ℕ × ℕ) : ℚ := (p.2.2:ℚ)/1000000
private def upperQ (m : ℕ) (b : Box) (line : ℕ) : ℚ :=
  let p := (upperPlanes m)[line]!
  aq p*b.rh+bq p*b.ch+dq p*(76-m:ℕ)

private def validUpper (m : ℕ) : Bool :=
  (upperPlanes m).all fun p => (List.range 39).all fun k =>
    decide (cq (40-m) k ≤ aq p*xq k+bq p*yq k+dq p)

private def validLower : Bool :=
  lowerPlanes.all fun a => decide (0 ≤ a.1) && decide (a.2 ≤ 0) && (List.range 39).all fun k =>
    decide (a.1*xq k+a.2 ≤ yq k)

private def lowerQ (m : ℕ) (b : Box) (line : ℕ) : ℚ :=
  let p := lowerPlanes[line]!
  p.1*b.rl+p.2*(76-m:ℕ)

private def priceQ (m : ℕ) (b : Box) : ℚ :=
  let r : ℚ := m+b.rl
  let d : ℚ := m+b.rh/2
  0.07575+0.00368919*(m+b.cl)+0.001237*(m*(r-1)+b.cl*(r-1/2))+
    0.000004*(m*max 0 ((r-1)^2-d+1)+b.cl*max 0 ((r-1/2)^2-d))

private def probQ (p : ℕ) : ℚ := (p:ℚ)/131072
private def markQ (n p : ℕ) : ℚ :=
  ((∑ k ∈ range 8, (n.choose k)*p^k*(131072-p)^(n-k)*markNat k : ℕ):ℚ)/
    (1000000*131072^n)
private def taylorQ (m : ℕ) (b : Box) (line : ℕ) : ℚ :=
  let x := upperQ m b line / (16*(40-m:ℕ))
  1-x+x^2/2-x^3/6+x^4/24-x^5/120

private def splitR (b : Box) : Box × Box :=
  let t := (b.rl+b.rh)/2
  (⟨b.rl,t,b.cl,b.ch⟩,⟨t,b.rh,b.cl,b.ch⟩)
private def splitU (b : Box) : Box × Box :=
  let t := (b.cl+b.ch)/2
  (⟨b.rl,b.rh,b.cl,t⟩,⟨b.rl,b.rh,t,b.ch⟩)

private def leafCheck (m : ℕ) (b : Box) : Chart → Bool
  | .above => decide ((133884/1000000)*b.rh < b.cl)
  | .lowImpossible line => decide (line < lowerPlanes.size) && decide (b.ch < lowerQ m b line)
  | .unit => decide (0 ≤ b.rl) && decide (0 ≤ b.cl) && decide (1 ≤ priceQ m b)
  | .valid line p => decide (0 ≤ b.rl) && decide (0 ≤ b.cl) &&
      decide (line < (upperPlanes m).size) && decide (p ≤ 131072) &&
      decide (0 ≤ upperQ m b line) && decide (0 ≤ taylorQ m b line) &&
      decide (probQ p ≤ (taylorQ m b line)^16) &&
      decide (markQ (40-m) p ≤ priceQ m b)
  | _ => false

private def check (m : ℕ) (b : Box) : Chart → Bool
  | .splitR l r => check m (splitR b).1 l && check m (splitR b).2 r
  | .splitU l r => check m (splitU b).1 l && check m (splitU b).2 r
  | t => leafCheck m b t

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem lowerChecked : validLower = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem chartOK (m : ℕ) (hm : 1 ≤ m) (hm' : m ≤ 11) :
    validUpper m = true ∧ ∃ c : Chart, check m (initial m) c = true := by
  interval_cases m
  · exact ⟨by decide +kernel,chart1,by decide +kernel⟩
  · exact ⟨by decide +kernel,chart2,by decide +kernel⟩
  · exact ⟨by decide +kernel,chart3,by decide +kernel⟩
  · exact ⟨by decide +kernel,chart4,by decide +kernel⟩
  · exact ⟨by decide +kernel,chart5,by decide +kernel⟩
  · exact ⟨by decide +kernel,chart6,by decide +kernel⟩
  · exact ⟨by decide +kernel,chart7,by decide +kernel⟩
  · exact ⟨by decide +kernel,chart8,by decide +kernel⟩
  · exact ⟨by decide +kernel,chart9,by decide +kernel⟩
  · exact ⟨by decide +kernel,chart10,by decide +kernel⟩
  · exact ⟨by decide +kernel,chart11,by decide +kernel⟩

attribute [irreducible] upperPlanes lowerPlanes

private theorem castMark (s : ℕ) : ((markNat s:ℚ):ℝ)/1000000 = phi s := by
  by_cases tail : 8 ≤ s
  · rw [phiTail _ tail]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le tail
    rw [Nat.add_comm]
    norm_num [markNat]
  · interval_cases s <;> norm_num [markNat,phi,w]

private theorem castY (k : ℕ) : (yq k:ℝ) = w (k+2)/((k+2:ℕ):ℝ) := by
  unfold yq xq
  push_cast
  have mk : (markNat (k+2):ℝ)/1000000 = w (k+2) := by
    simpa [phi] using castMark (k+2)
  rw [←mk]
  ring

private theorem castX (k : ℕ) : (xq k:ℝ) = 1/((k+2:ℕ):ℝ) := by unfold xq; push_cast; rfl

private theorem castPrice (m : ℕ) (b : Box) : (priceQ m b:ℝ) = lowerPrice m b.rl b.rh b.cl := by
  unfold priceQ lowerPrice
  push_cast
  rfl

private theorem markQSound {n p : ℕ} (hn : 7 ≤ n) (hp : p ≤ 131072) :
    (markQ n p:ℝ) = Cap79Prefix.binomial n (probQ p) phi := by
  unfold markQ Cap79Prefix.binomial probQ
  push_cast [Nat.cast_sub hp]
  rw [sum_div,←sum_subset (show range 8 ⊆ range (n+1) by
    intro k hk; simp only [mem_range] at hk ⊢; omega)]
  · apply sum_congr rfl
    intro k hk
    have le : k ≤ n := by simp only [mem_range] at hk; omega
    rw [←castMark]
    push_cast
    have e : (1:ℝ)-(p:ℝ)/131072 = (131072-p)/131072 := by ring
    rw [e,div_pow,div_pow]
    have pows : (131072:ℝ)^n = 131072^k*131072^(n-k) := by rw [←pow_add,Nat.add_sub_of_le le]
    rw [pows]
    ring
  · intro j _ hj
    rw [phiTail _ (by simpa [mem_range] using hj),mul_zero]

private theorem expFloor {m : ℕ} {b : Box} {line p : ℕ}
    (_hn : 0 < 40-m) (base : 0 ≤ upperQ m b line) (t : 0 ≤ taylorQ m b line)
    (test : probQ p ≤ (taylorQ m b line)^16) :
    (probQ p:ℝ) ≤ Real.exp (-(upperQ m b line:ℝ)/(40-m:ℕ)) := by
  let x := (upperQ m b line:ℝ)/(16*((40-m:ℕ):ℝ))
  have xn : 0 ≤ x := div_nonneg (by exact_mod_cast base) (by positivity)
  have he := Cap79Probability.polynomialLower x xn
  have heq : (taylorQ m b line:ℝ) = 1-x+x^2/2-x^3/6+x^4/24-x^5/120 := by
    unfold taylorQ x
    push_cast
    rfl
  have a : (probQ p:ℝ) ≤ (taylorQ m b line:ℝ)^16 := by exact_mod_cast test
  have t' : (0:ℝ) ≤ (taylorQ m b line:ℝ) := by exact_mod_cast t
  apply a.trans
  rw [←show (Real.exp (-x))^16 = Real.exp (-(upperQ m b line:ℝ)/(40-m:ℕ)) by
    rw [←Real.exp_natCast_mul]; push_cast; congr 1; dsimp [x]; ring]
  exact pow_le_pow_left₀ t' (heq ▸ he) 16

set_option maxHeartbeats 500000 in
private theorem legalLeaf (m : ℕ) (t : Chart) (b : Box) {r u : ℝ} (inb : Inside b r u)
    (good : check m b t = true)
    (notAbove : u ≤ (133884/1000000)*r)
    (notBelow : ∀ l, l < lowerPlanes.size →
      ((lowerPlanes[l]!).1:ℝ)*r+((lowerPlanes[l]!).2:ℝ)*(76-m:ℕ) ≤ u) :
    ∃ c, Inside c r u ∧ 0 ≤ c.rl ∧ 0 ≤ c.cl ∧
      (1 ≤ priceQ m c ∨ ∃ l p, l < (upperPlanes m).size ∧ p ≤ 131072 ∧
        0 ≤ upperQ m c l ∧ 0 ≤ taylorQ m c l ∧ probQ p ≤ (taylorQ m c l)^16 ∧
        markQ (40-m) p ≤ priceQ m c) := by
  induction t generalizing b with
  | above =>
      have q : (133884/1000000)*b.rh < b.cl := of_decide_eq_true good
      have q' : (133884/1000000:ℝ)*(b.rh:ℝ) < (b.cl:ℝ) := by
        have cast := (Rat.cast_lt (K:=ℝ)).2 q
        simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] using cast
      have mul := mul_le_mul_of_nonneg_left inb.2.1 (by norm_num : (0:ℝ) ≤ 133884/1000000)
      change u ≤ (133884/1000000:ℝ)*r at notAbove
      have lo := inb.2.2.1
      linarith only [q',lo,mul,notAbove]
  | lowImpossible l =>
      have h := Bool.and_eq_true_iff.mp good
      have ll : l < lowerPlanes.size := of_decide_eq_true h.1
      have bad : b.ch < lowerQ m b l := of_decide_eq_true h.2
      have bad' : (b.ch:ℝ) < ((lowerPlanes[l]!).1:ℝ)*(b.rl:ℝ)+
          ((lowerPlanes[l]!).2:ℝ)*(76-m:ℕ) := by
        unfold lowerQ at bad
        exact_mod_cast bad
      have a : 0 ≤ (lowerPlanes[l]!).1 := by
        rw [getElem!_pos lowerPlanes l ll]
        exact of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ((Array.all_eq_true.mp lowerChecked) l ll)).1).1
      have a' : 0 ≤ ((lowerPlanes[l]!).1:ℝ) := by exact_mod_cast a
      linarith only [bad',notBelow l ll,inb.2.2.2,mul_le_mul_of_nonneg_left inb.1 a']
  | unit =>
      simp only [check,leafCheck,Bool.and_eq_true,decide_eq_true_eq] at good
      exact ⟨b,inb,good.1.1,good.1.2,Or.inl good.2⟩
  | valid l p =>
      simp only [check,leafCheck,Bool.and_eq_true,decide_eq_true_eq] at good
      obtain ⟨⟨⟨⟨⟨⟨⟨a,d⟩,i⟩,v⟩,e⟩,f⟩,g⟩,h⟩ := good
      exact ⟨b,inb,a,d,Or.inr ⟨l,p,i,v,e,f,g,h⟩⟩
  | splitR l t left right =>
      obtain ⟨goodL,goodR⟩ := Bool.and_eq_true_iff.mp good
      by_cases h : r ≤ (((b.rl+b.rh)/2:ℚ):ℝ)
      · exact left (splitR b).1 ⟨inb.1,h,inb.2.2⟩ goodL
      · exact right (splitR b).2 ⟨(not_le.mp h).le,inb.2⟩ goodR
  | splitU l t left right =>
      obtain ⟨goodL,goodR⟩ := Bool.and_eq_true_iff.mp good
      by_cases h : u ≤ (((b.cl+b.ch)/2:ℚ):ℝ)
      · exact left (splitU b).1 ⟨inb.1,inb.2.1,inb.2.2.1,h⟩ goodL
      · exact right (splitU b).2 ⟨inb.1,inb.2.1,(not_le.mp h).le,inb.2.2.2⟩ goodR

private theorem aboveRow (k : ℕ) (hk : k < 39) : yq k ≤ (133884/1000000)*xq k := by
  interval_cases k <;> decide +kernel

private theorem wBelowChoice (U : Finset I) (L : I → Finset (Fin 40)) (p : ℝ)
    (bound : ∀ g : U → Fin 40, w (missCount g) ≤ p) : Cap77RebalancedGraph.Pays U L p := by
  have count : (starChoices U L).card = ∏ i ∈ U, (L i).card := by
    rw [starChoices,Fintype.card_piFinset,prod_coe_sort U (fun j => (L j).card)]
  unfold Cap77RebalancedGraph.Pays
  calc
    _ ≤ ∑ g ∈ starChoices U L, p := sum_le_sum fun g _ => bound g
    _ = _ := by rw [sum_const,nsmul_eq_mul,count,Nat.cast_prod]

set_option maxHeartbeats 1000000 in
/-- The bare price either reaches one or covers the entire convex extended mark.
The disjunction permits reusing the occupancy comparison under padding. -/
theorem unitOrPhi (U : Finset I) (degree : U.card ≤ 76) (L : I → Finset (Fin 40))
    (pos : ∀ i ∈ U, 0 < (L i).card)
    (mpos : 1 ≤ (Cap77SingletonLarge.singletonRows U L).card)
    (mmax : (Cap77SingletonLarge.singletonRows U L).card ≤ 11) :
    let price := Cap77NarrowBudget.price U (fun i => (L i).card) 0.07575 0.00368919
    1 ≤ price ∨ (∑ g ∈ starChoices U L, phi (missCount g)) ≤
      (∏ i ∈ U, ((L i).card:ℝ))*price := by
  classical
  let B := Cap77SingletonLarge.singletonRows U L
  let N := U \ B
  let m := B.card
  let s (i : I) := (L i).card
  let r : ℝ := ∑ i ∈ N, 1/(s i:ℝ)
  let u : ℝ := ∑ i ∈ N, w (s i)/(s i:ℝ)
  have sub : B ⊆ U := filter_subset _ _
  have one (i) (hi : i ∈ B) : s i = 1 := (mem_filter.mp hi).2
  have wide (i) (hi : i ∈ N) : 2 ≤ s i ∧ s i ≤ 40 := by
    obtain ⟨hit,hout⟩ := mem_sdiff.mp hi
    have h : 0 < s i := pos i hit
    have hne : s i ≠ 1 := fun e => hout (mem_filter.mpr ⟨hit,e⟩)
    exact ⟨by omega,by simpa [s] using card_le_card (subset_univ (L i))⟩
  have cardN : N.card ≤ 76-m := by
    rw [card_sdiff_of_subset sub]
    exact Nat.sub_le_sub_right degree _
  have con (i) (hi : i ∈ N) : ∃ k < 39, s i = k+2 := by
    obtain ⟨a,b⟩ := wide i hi
    exact ⟨s i-2,by omega,by omega⟩
  have above : u ≤ (133884/1000000)*r := by
    unfold r u
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    obtain ⟨k,hk,se⟩ := con i hi
    rw [se,←castY,←castX]
    have cast := (Rat.cast_le (K:=ℝ)).2 (aboveRow k hk)
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] using cast
  have below (l : ℕ) (hl : l < lowerPlanes.size) :
      ((lowerPlanes[l]!).1:ℝ)*r+((lowerPlanes[l]!).2:ℝ)*(76-m:ℕ) ≤ u := by
    have valid := (Array.all_eq_true.mp lowerChecked) l hl
    have valid' := (Bool.and_eq_true_iff.mp valid).2
    rw [getElem!_pos lowerPlanes l hl]
    have negQ : lowerPlanes[l].2 ≤ 0 :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).2
    have negR : (lowerPlanes[l].2:ℝ) ≤ 0 := by exact_mod_cast negQ
    have cardR : (N.card:ℝ) ≤ ((76-m:ℕ):ℝ) := by exact_mod_cast cardN
    calc
      _ ≤ (lowerPlanes[l].1:ℝ)*r+(lowerPlanes[l].2:ℝ)*(N.card:ℝ) := by
        linarith only [mul_le_mul_of_nonpos_left cardR negR]
      _ = ∑ i ∈ N, ((lowerPlanes[l].1:ℝ)*(1/(s i:ℝ))+(lowerPlanes[l].2:ℝ)) := by
        simp only [r,mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul]
        ring
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        obtain ⟨k,hk,se⟩ := con i hi
        rw [se,←castY,←castX]
        exact_mod_cast (of_decide_eq_true (List.all_eq_true.mp valid' k (List.mem_range.mpr hk)) :
          lowerPlanes[l].1*xq k+lowerPlanes[l].2 ≤ yq k)
  have rlo : 0 ≤ r := sum_nonneg fun i _ => by positivity
  have rhi : r ≤ ((76-m:ℕ):ℝ)/2 := by
    calc
      _ ≤ ∑ _ ∈ N, (1/2:ℝ) := by
        apply sum_le_sum
        intro i hi
        exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (wide i hi).1)
      _ = (N.card:ℝ)/2 := by simp only [sum_const,nsmul_eq_mul]; ring
      _ ≤ _ := by
        have h : (N.card:ℝ) ≤ ((76-m:ℕ):ℝ) := by exact_mod_cast cardN
        linarith only [h]
  have uno : 0 ≤ u := sum_nonneg fun i _ => div_nonneg (wNonneg _) (Nat.cast_nonneg _)
  have uhi : u ≤ (133884/1000000)*((76-m:ℕ):ℝ)/2 := by linarith only [above,rhi]
  have init : Inside (initial m) r u := by
    unfold Inside initial
    push_cast
    exact ⟨rlo,rhi,uno,uhi⟩
  obtain ⟨valid,c,cGood⟩ := chartOK m mpos mmax
  obtain ⟨b,inb,nonR,nonU,claim⟩ := legalLeaf m c _ init cGood above below
  have pFloor := priceFloor U B sub s one (fun i hi => (wide i hi).1) mpos
    (by exact_mod_cast nonR) (by exact_mod_cast nonU) inb.1 inb.2.1 inb.2.2.1
  rw [←castPrice] at pFloor
  rcases claim with unit | ⟨l,p,hl,hp,nonLoad,nonTail,tail,mark⟩
  · have u' : (1:ℝ) ≤ (priceQ m b:ℝ) := by exact_mod_cast unit
    exact Or.inl (u'.trans pFloor)
  · let excluded := B.biUnion L
    have hEx : excluded.card ≤ m := by
      refine card_biUnion_le.trans ?_
      rw [sum_congr rfl one, sum_const,nsmul_eq_mul,mul_one]
      exact le_rfl
    have hn : 0 < 40-m := by have v : m ≤ 11 := mmax; omega
    have hk : 40-m ≤ ((univ : Finset (Fin 40)) \ excluded).card := by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
      omega
    obtain ⟨K,hK,cardK⟩ := exists_subset_card_eq hk
    have away (i) (hi : i ∈ B) (c) (hc : c ∈ K) : c ∉ L i :=
      fun h => (mem_sdiff.mp (hK hc)).2 (mem_biUnion.mpr ⟨i,hi,h⟩)
    let load : ℝ := ∑ i ∈ N, ((min (s i) (40-m):ℕ):ℝ)*Cap79Mean.logCost (s i)
    have loadUpper : load ≤ (upperQ m b l:ℝ) := by
      let g := (upperPlanes m)[l]'hl
      have vf := (Array.all_eq_true.mp valid) l hl
      have vs (i) (hi : i ∈ N) :
          ((min (s i) (40-m):ℕ):ℝ)*Cap79Mean.logCost (s i) ≤
          (aq g:ℝ)*(1/(s i:ℝ))+(bq g:ℝ)*(w (s i)/(s i:ℝ))+(dq g:ℝ) := by
        obtain ⟨k,hk,se⟩ := con i hi
        have log := (Cap77WidthChart.rowLogs hk).2.1
        have muln : (0:ℝ) ≤ ↑(min (k+2) (40-m)) := Nat.cast_nonneg _
        have sd : (0:ℝ) < ((k+2:ℕ):ℝ) := by positivity
        have log' : Cap79Mean.logCost (k+2) ≤
            ((rowTicks[k]!).logCostHi:ℝ)/scale/((k+2:ℕ):ℝ) :=
          (le_div_iff₀ sd).2 (by simpa only [Cap79Mean.logCost,mul_comm] using log)
        have co := mul_le_mul_of_nonneg_left log' muln
        rw [se,←castY,←castX]
        refine co.trans ?_
        have val : cq (40-m) k ≤ aq g*xq k+bq g*yq k+dq g :=
          of_decide_eq_true ((List.all_eq_true.mp vf) _ (List.mem_range.mpr hk))
        have valR : (cq (40-m) k:ℝ) ≤ (aq g:ℝ)*(xq k:ℝ)+(bq g:ℝ)*(yq k:ℝ)+(dq g:ℝ) := by
          exact_mod_cast val
        simpa [cq,min_comm,mul_div_assoc] using valR
      have fld := sum_le_sum vs
      rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,sum_const,nsmul_eq_mul] at fld
      change load ≤ (aq g:ℝ)*r+(bq g:ℝ)*u+(N.card:ℝ)*(dq g:ℝ) at fld
      have an : (0:ℝ) ≤ (aq g:ℝ) := by unfold aq; positivity
      have bn : (0:ℝ) ≤ (bq g:ℝ) := by unfold bq; positivity
      have dn : (0:ℝ) ≤ (dq g:ℝ) := by unfold dq; positivity
      have cardR : (N.card:ℝ) ≤ ((76-m:ℕ):ℝ) := by exact_mod_cast cardN
      unfold upperQ
      rw [getElem!_pos (upperPlanes m) l hl]
      push_cast
      linarith only [fld,mul_le_mul_of_nonneg_left inb.2.1 an,mul_le_mul_of_nonneg_left inb.2.2.2 bn, mul_le_mul_of_nonneg_right cardR dn]
    have pR := expFloor hn nonLoad nonTail tail
    have orderExp : (probQ p:ℝ) ≤ Real.exp (-load/(40-m:ℕ)) := by
      have nR : (0:ℝ) < ((40-m:ℕ):ℝ) := by exact_mod_cast hn
      exact pR.trans (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg loadUpper) nR.le))
    have mean := Cap79Mean.meanOn U L K pos away (by rw [cardK]; exact hn)
    dsimp only at mean
    rw [cardK] at mean
    change ((40-m:ℕ):ℝ)*Real.exp (-load/(40-m:ℕ)) ≤
      ∑ c ∈ K, ∏ i ∈ U, avoidCoupon (L i) c at mean
    have pn : (0:ℝ) ≤ (probQ p:ℝ) := by unfold probQ; positivity
    have p1 : (probQ p:ℝ) ≤ 1 := by
      unfold probQ
      push_cast
      exact (div_le_one (by norm_num)).2 (by exact_mod_cast hp)
    have bMark := Cap79Prefix.prefixBound U L K (probQ p) ⟨pn,p1⟩ phi Cap77ZeroFibre.phiAntitone
      phiConvex (by rw [cardK]; exact (mul_le_mul_of_nonneg_left orderExp (Nat.cast_nonneg _)).trans mean)
    rw [cardK,←markQSound (by have a : m ≤ 11 := mmax; omega) hp] at bMark
    exact Or.inr (bMark.trans (mul_le_mul_of_nonneg_left
      ((show (markQ (40-m) p:ℝ) ≤ (priceQ m b:ℝ) by exact_mod_cast mark).trans pFloor)
      (prod_nonneg fun _ _ => Nat.cast_nonneg _)))

/-- Every degree-76 positive fibre with one through eleven singleton rows pays
the original graph price, with all list incidences retained. -/
theorem rawTopFew (U : Finset I) (degree : U.card = 76) (L : I → Finset (Fin 40))
    (pos : ∀ i ∈ U, 0 < (L i).card)
    (mpos : 1 ≤ (Cap77SingletonLarge.singletonRows U L).card)
    (mmax : (Cap77SingletonLarge.singletonRows U L).card ≤ 11) :
    Cap77RebalancedGraph.Pays U L (Cap77RebalancedGraph.price76 U (fun i => (L i).card)) := by
  have larger : Cap77NarrowBudget.price U (fun i => (L i).card) 0.07575 0.00368919 ≤
      Cap77RebalancedGraph.price76 U (fun i => (L i).card) := by
    have posCharge : 0 ≤ Cap77RebalancedGraph.productCharge U (fun i => (L i).card) := by
      unfold Cap77RebalancedGraph.productCharge
      have p : 0 ≤ ∏ i ∈ U, (1+2/((L i).card:ℝ)) := prod_nonneg fun i _ => by positivity
      positivity
    unfold Cap77RebalancedGraph.price76
    linarith only [posCharge]
  rcases unitOrPhi U degree.le L pos mpos mmax with unit | mark
  · exact wBelowChoice U L _ (fun _ => (wLeOne _).trans (unit.trans larger))
  · exact (sum_le_sum (s:=starChoices U L) (fun _ _ => wLePhi _)).trans
      (mark.trans (mul_le_mul_of_nonneg_left larger (prod_nonneg fun _ _ => Nat.cast_nonneg _)))

/-- Two through eleven singleton rows also pay the lower-degree price,
using the same chart without adding any actual rows. -/
theorem rawLowFew (U : Finset I) (degree : U.card ≤ 75) (L : I → Finset (Fin 40))
    (pos : ∀ i ∈ U, 0 < (L i).card)
    (mmin : 2 ≤ (Cap77SingletonLarge.singletonRows U L).card)
    (mmax : (Cap77SingletonLarge.singletonRows U L).card ≤ 11) :
    Cap77RebalancedGraph.Pays U L (Cap77NarrowBudget.price U (fun i => (L i).card) 0.0725 0.0057) := by
  let B := Cap77SingletonLarge.singletonRows U L
  let s (i : I) := (L i).card
  have sub : B ⊆ U := filter_subset _ _
  have sf (i) (hi : i ∈ B) : w (s i)/(s i:ℝ) = 1 := by
    have one : s i = 1 := (mem_filter.mp hi).2
    simp [one,w]
  have first : (2:ℝ) ≤ Cap77NarrowBudget.first U s :=
    (show (2:ℝ) ≤ (B.card:ℝ) by exact_mod_cast mmin).trans (by
      unfold Cap77NarrowBudget.first
      have h := sum_le_sum_of_subset_of_nonneg (f:=fun i => w (s i)/(s i:ℝ)) sub
        (fun i _ _ => div_nonneg (wNonneg _) (Nat.cast_nonneg _))
      rw [sum_congr rfl sf,sum_const,nsmul_eq_mul,mul_one] at h
      exact h)
  have larger : Cap77NarrowBudget.price U s 0.07575 0.00368919 ≤
      Cap77NarrowBudget.price U s 0.0725 0.0057 := by
    unfold Cap77NarrowBudget.price
    linarith only [first]
  rcases unitOrPhi U (by omega) L pos (by omega) mmax with unit | mark
  · exact wBelowChoice U L _ (fun _ => (wLeOne _).trans (unit.trans larger))
  · exact (sum_le_sum (s:=starChoices U L) (fun _ _ => wLePhi _)).trans
      (mark.trans (mul_le_mul_of_nonneg_left larger (prod_nonneg fun _ _ => Nat.cast_nonneg _)))

end
end TriangleFreeTransition.Cap77PositiveTop

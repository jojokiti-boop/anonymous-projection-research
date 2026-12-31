import FirstP
noncomputable section
namespace F6.Geo
set_option maxHeartbeats 6000000
set_option maxRecDepth 4000

theorem first_P_2 : firstP 2 3 5 := by
  refine certifyP (x:=1/4) (by decide) (by decide) (by unfold inBand; decide)
    (by norm_num) (by norm_num) (by norm_num [gainP]) (by norm_num [gainP]) ?_
  intro r j hr hn hb
  have h : r = 1 ∨ r = 2 := by omega
  rcases h with rfl | rfl
  · exact excludeP (m:=1) (x:=17/32) (by decide) hb (by unfold inBand; decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [gainP])
  · exact excludeP (m:=3) (x:=7/16) (by decide) hb (by unfold inBand; decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [gainP])

theorem first_P_3 : firstP 3 7 11 := by
  refine certifyP (x:=7/16) (by decide) (by decide) (by unfold inBand; decide)
    (by norm_num) (by norm_num) (by norm_num [gainP]) (by norm_num [gainP]) ?_
  intro r j hr hn hb
  have h : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact excludeP (m:=2) (x:=19/32) (by decide) hb (by unfold inBand; decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [gainP])
  · exact excludeP (m:=5) (x:=17/32) (by decide) hb (by unfold inBand; decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [gainP])
  · exact excludeP (m:=7) (x:=33/64) (by decide) hb (by unfold inBand; decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [gainP])
  · exact excludeP (m:=8) (x:=1/2) (by decide) hb (by unfold inBand; decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [gainP])
  · exact excludeP (m:=9) (x:=1/2) (by decide) hb (by unfold inBand; decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [gainP])
  · exact excludeP (m:=10) (x:=31/64) (by decide) hb (by unfold inBand; decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [gainP])

theorem first_P_4 : firstP 4 3 10 := by
  refine certifyP (x:=1/2) (by decide) (by decide) (by unfold inBand; decide)
    (by norm_num) (by norm_num) (by norm_num [gainP]) (by norm_num [gainP]) ?_
  intro r j hr hn hb
  have h : r = 1 ∨ r = 2 := by omega
  rcases h with rfl | rfl
  · exact excludeP (m:=3) (x:=21/32) (by decide) hb (by unfold inBand; decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [gainP])
  · exact excludeP (m:=7) (x:=19/32) (by decide) hb (by unfold inBand; decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [gainP])

theorem first_P_5 : firstP 5 7 19 := by
  refine certifyP (x:=1/2) (by decide) (by decide) (by unfold inBand; decide)
    (by norm_num) (by norm_num) (by norm_num [gainP]) (by norm_num [gainP]) ?_
  intro r j hr hn hb
  have h : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact excludeP (m:=4) (x:=11/16) (by decide) hb (by unfold inBand; decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [gainP])
  · exact excludeP (m:=9) (x:=21/32) (by decide) hb (by unfold inBand; decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [gainP])
  · exact excludeP (m:=12) (x:=5/8) (by decide) hb (by unfold inBand; decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [gainP])
  · exact excludeP (m:=14) (x:=5/8) (by decide) hb (by unfold inBand; decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [gainP])
  · exact excludeP (m:=16) (x:=39/64) (by decide) hb (by unfold inBand; decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [gainP])
  · exact excludeP (m:=17) (x:=19/32) (by decide) hb (by unfold inBand; decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [gainP])

theorem first_P_6 : firstP 6 9 25 := by
  refine certifyP (x:=1/2) (by decide) (by decide) (by unfold inBand; decide)
    (by norm_num) (by norm_num) (by norm_num [gainP]) (by norm_num [gainP]) ?_
  intro r j hr hn hb
  have h : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excludeP (m:=5) (x:=23/32) (by decide) hb (by unfold inBand; decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [gainP])
  · exact excludeP (m:=11) (x:=11/16) (by decide) hb (by unfold inBand; decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [gainP])
  · exact excludeP (m:=15) (x:=43/64) (by decide) hb (by unfold inBand; decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [gainP])
  · exact excludeP (m:=17) (x:=21/32) (by decide) hb (by unfold inBand; decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [gainP])
  · exact excludeP (m:=19) (x:=21/32) (by decide) hb (by unfold inBand; decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [gainP])
  · exact excludeP (m:=21) (x:=83/128) (by decide) hb (by unfold inBand; decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [gainP])
  · exact excludeP (m:=22) (x:=41/64) (by decide) hb (by unfold inBand; decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [gainP])
  · exact excludeP (m:=23) (x:=5/8) (by decide) hb (by unfold inBand; decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [gainP])

theorem first_P_7 : firstP 7 3 18 := by
  refine certifyP (x:=5/8) (by decide) (by decide) (by unfold inBand; decide)
    (by norm_num) (by norm_num) (by norm_num [gainP]) (by norm_num [gainP]) ?_
  intro r j hr hn hb
  have h : r = 1 ∨ r = 2 := by omega
  rcases h with rfl | rfl
  · exact excludeP (m:=6) (x:=3/4) (by decide) hb (by unfold inBand; decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [gainP])
  · exact excludeP (m:=13) (x:=45/64) (by decide) hb (by unfold inBand; decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [gainP])

theorem first_P_8 : firstP 8 21 43 := by
  refine certifyP (x:=5/8) (by decide) (by decide) (by unfold inBand; decide)
    (by norm_num) (by norm_num) (by norm_num [gainP]) (by norm_num [gainP]) ?_
  intro r j hr hn hb
  have h : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 ∨ r = 16 ∨ r = 17 ∨ r = 18 ∨ r = 19 ∨ r = 20 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excludeP (m:=7) (x:=49/64) (by decide) hb (by unfold inBand; decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [gainP])
  · exact excludeP (m:=15) (x:=47/64) (by decide) hb (by unfold inBand; decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [gainP])
  · exact excludeP (m:=20) (x:=23/32) (by decide) hb (by unfold inBand; decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [gainP])
  · exact excludeP (m:=23) (x:=23/32) (by decide) hb (by unfold inBand; decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [gainP])
  · exact excludeP (m:=26) (x:=91/128) (by decide) hb (by unfold inBand; decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [gainP])
  · exact excludeP (m:=28) (x:=45/64) (by decide) hb (by unfold inBand; decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [gainP])
  · exact excludeP (m:=30) (x:=45/64) (by decide) hb (by unfold inBand; decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [gainP])
  · exact excludeP (m:=31) (x:=11/16) (by decide) hb (by unfold inBand; decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [gainP])
  · exact excludeP (m:=33) (x:=179/256) (by decide) hb (by unfold inBand; decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [gainP])
  · exact excludeP (m:=34) (x:=89/128) (by decide) hb (by unfold inBand; decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [gainP])
  · exact excludeP (m:=35) (x:=89/128) (by decide) hb (by unfold inBand; decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [gainP])
  · exact excludeP (m:=36) (x:=11/16) (by decide) hb (by unfold inBand; decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [gainP])
  · exact excludeP (m:=37) (x:=11/16) (by decide) hb (by unfold inBand; decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [gainP])
  · exact excludeP (m:=38) (x:=177/256) (by decide) hb (by unfold inBand; decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [gainP])
  · exact excludeP (m:=39) (x:=177/256) (by decide) hb (by unfold inBand; decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [gainP])
  · exact excludeP (m:=39) (x:=11/16) (by decide) hb (by unfold inBand; decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [gainP])
  · exact excludeP (m:=40) (x:=11/16) (by decide) hb (by unfold inBand; decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [gainP])
  · exact excludeP (m:=41) (x:=11/16) (by decide) hb (by unfold inBand; decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [gainP])
  · exact excludeP (m:=41) (x:=11/16) (by decide) hb (by unfold inBand; decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [gainP])
  · exact excludeP (m:=42) (x:=11/16) (by decide) hb (by unfold inBand; decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [gainP])

theorem first_P_9 : firstP 9 3 23 := by
  refine certifyP (x:=95/128) (by decide) (by decide) (by unfold inBand; decide)
    (by norm_num) (by norm_num) (by norm_num [gainP]) (by norm_num [gainP]) ?_
  intro r j hr hn hb
  have h : r = 1 ∨ r = 2 := by omega
  rcases h with rfl | rfl
  · exact excludeP (m:=8) (x:=25/32) (by decide) hb (by unfold inBand; decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [gainP])
  · exact excludeP (m:=17) (x:=3/4) (by decide) hb (by unfold inBand; decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [gainP])

theorem first_P_10 : firstP 10 5 33 := by
  refine certifyP (x:=3/4) (by decide) (by decide) (by unfold inBand; decide)
    (by norm_num) (by norm_num) (by norm_num [gainP]) (by norm_num [gainP]) ?_
  intro r j hr hn hb
  have h : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact excludeP (m:=9) (x:=51/64) (by decide) hb (by unfold inBand; decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [gainP])
  · exact excludeP (m:=19) (x:=49/64) (by decide) hb (by unfold inBand; decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [gainP])
  · exact excludeP (m:=25) (x:=97/128) (by decide) hb (by unfold inBand; decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [gainP])
  · exact excludeP (m:=29) (x:=3/4) (by decide) hb (by unfold inBand; decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [gainP])
end F6.Geo

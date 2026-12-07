module

public import ReuseRolesData

@[expose] public section

namespace Hypertree.Portal.Reuse
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

def back : Nat := 0
def plug : Nat := 1
def arm : Nat := 2
def hub : Nat := 3
def fan : Nat := 4

def centerLast (i:Nat) : Bool := (slots1[i]! != 2) && (slots2[i]! != 2)
def centerFirst (i:Nat) : Bool := (slots0[i]! != 2) && (slots1[i]! != 2)
def coreOverlap (i:Nat) : Bool := stateTags1[i]! == 6 || lastTags[i]! == 6

def shapeAllowed (i j:Nat) : Bool :=
  stateTags1[i]! == firstTags[j]! && lastTags[i]! == stateTags1[j]! &&
  (if families[i]! == back && families[j]! == back then coreOverlap i else true) &&
  (if families[i]! == plug && families[j]! == plug then centerLast i && centerFirst j else true) &&
  !(families[i]! == arm && families[j]! == arm) &&
  !(families[i]! == hub && families[j]! == hub) &&
  (if families[i]! == fan && (families[j]! == fan || families[j]! == hub)
    then centerLast i else true) &&
  (if families[j]! == fan && (families[i]! == fan || families[i]! == hub)
    then centerFirst j else true)

def shapeCheck (i:Nat) : Bool :=
  (List.range totalStates).all (fun j => !shapeAllowed i j || (next[i]!).contains j)

theorem shape_check_0 : shapeCheck 0=true := by decide
theorem shape_check_1 : shapeCheck 1=true := by decide
theorem shape_check_2 : shapeCheck 2=true := by decide
theorem shape_check_3 : shapeCheck 3=true := by decide
theorem shape_check_4 : shapeCheck 4=true := by decide
theorem shape_check_5 : shapeCheck 5=true := by decide
theorem shape_check_6 : shapeCheck 6=true := by decide
theorem shape_check_7 : shapeCheck 7=true := by decide
theorem shape_check_8 : shapeCheck 8=true := by decide
theorem shape_check_9 : shapeCheck 9=true := by decide
theorem shape_check_10 : shapeCheck 10=true := by decide
theorem shape_check_11 : shapeCheck 11=true := by decide
theorem shape_check_12 : shapeCheck 12=true := by decide
theorem shape_check_13 : shapeCheck 13=true := by decide
theorem shape_check_14 : shapeCheck 14=true := by decide
theorem shape_check_15 : shapeCheck 15=true := by decide
theorem shape_check_16 : shapeCheck 16=true := by decide
theorem shape_check_17 : shapeCheck 17=true := by decide
theorem shape_check_18 : shapeCheck 18=true := by decide
theorem shape_check_19 : shapeCheck 19=true := by decide
theorem shape_check_20 : shapeCheck 20=true := by decide
theorem shape_check_21 : shapeCheck 21=true := by decide
theorem shape_check_22 : shapeCheck 22=true := by decide
theorem shape_check_23 : shapeCheck 23=true := by decide
theorem shape_check_24 : shapeCheck 24=true := by decide
theorem shape_check_25 : shapeCheck 25=true := by decide
theorem shape_check_26 : shapeCheck 26=true := by decide
theorem shape_check_27 : shapeCheck 27=true := by decide
theorem shape_check_28 : shapeCheck 28=true := by decide
theorem shape_check_29 : shapeCheck 29=true := by decide
theorem shape_check_30 : shapeCheck 30=true := by decide
theorem shape_check_31 : shapeCheck 31=true := by decide
theorem shape_check_32 : shapeCheck 32=true := by decide
theorem shape_check_33 : shapeCheck 33=true := by decide
theorem shape_check_34 : shapeCheck 34=true := by decide
theorem shape_check_35 : shapeCheck 35=true := by decide
theorem shape_check_36 : shapeCheck 36=true := by decide
theorem shape_check_37 : shapeCheck 37=true := by decide
theorem shape_check_38 : shapeCheck 38=true := by decide
theorem shape_check_39 : shapeCheck 39=true := by decide
theorem shape_check_40 : shapeCheck 40=true := by decide
theorem shape_check_41 : shapeCheck 41=true := by decide
theorem shape_check_42 : shapeCheck 42=true := by decide
theorem shape_check_43 : shapeCheck 43=true := by decide
theorem shape_check_44 : shapeCheck 44=true := by decide
theorem shape_check_45 : shapeCheck 45=true := by decide
theorem shape_check_46 : shapeCheck 46=true := by decide
theorem shape_check_47 : shapeCheck 47=true := by decide
theorem shape_check_48 : shapeCheck 48=true := by decide
theorem shape_check_49 : shapeCheck 49=true := by decide
theorem shape_check_50 : shapeCheck 50=true := by decide
theorem shape_check_51 : shapeCheck 51=true := by decide
theorem shape_check_52 : shapeCheck 52=true := by decide
theorem shape_check_53 : shapeCheck 53=true := by decide
theorem shape_check_54 : shapeCheck 54=true := by decide
theorem shape_check_55 : shapeCheck 55=true := by decide
theorem shape_check_56 : shapeCheck 56=true := by decide
theorem shape_check_57 : shapeCheck 57=true := by decide
theorem shape_check_58 : shapeCheck 58=true := by decide
theorem shape_check_59 : shapeCheck 59=true := by decide
theorem shape_check_60 : shapeCheck 60=true := by decide
theorem shape_check_61 : shapeCheck 61=true := by decide
theorem shape_check_62 : shapeCheck 62=true := by decide
theorem shape_check_63 : shapeCheck 63=true := by decide
theorem shape_check_64 : shapeCheck 64=true := by decide
theorem shape_check_65 : shapeCheck 65=true := by decide
theorem shape_check_66 : shapeCheck 66=true := by decide
theorem shape_check_67 : shapeCheck 67=true := by decide
theorem shape_check_68 : shapeCheck 68=true := by decide
theorem shape_check_69 : shapeCheck 69=true := by decide
theorem shape_check_70 : shapeCheck 70=true := by decide
theorem shape_check_71 : shapeCheck 71=true := by decide
theorem shape_check_72 : shapeCheck 72=true := by decide
theorem shape_check_73 : shapeCheck 73=true := by decide
theorem shape_check_74 : shapeCheck 74=true := by decide
theorem shape_check_75 : shapeCheck 75=true := by decide
theorem shape_check_76 : shapeCheck 76=true := by decide
theorem shape_check_77 : shapeCheck 77=true := by decide
theorem shape_check_78 : shapeCheck 78=true := by decide
theorem shape_check_79 : shapeCheck 79=true := by decide
theorem shape_check_80 : shapeCheck 80=true := by decide
theorem shape_check_81 : shapeCheck 81=true := by decide
theorem shape_check_82 : shapeCheck 82=true := by decide
theorem shape_check_83 : shapeCheck 83=true := by decide
theorem shape_check_84 : shapeCheck 84=true := by decide
theorem shape_check_85 : shapeCheck 85=true := by decide
theorem shape_check_86 : shapeCheck 86=true := by decide
theorem shape_check_87 : shapeCheck 87=true := by decide
theorem shape_check_88 : shapeCheck 88=true := by decide
theorem shape_check_89 : shapeCheck 89=true := by decide
theorem shape_check_90 : shapeCheck 90=true := by decide
theorem shape_check_91 : shapeCheck 91=true := by decide
theorem shape_check_92 : shapeCheck 92=true := by decide
theorem shape_check_93 : shapeCheck 93=true := by decide
theorem shape_check_94 : shapeCheck 94=true := by decide
theorem shape_check_95 : shapeCheck 95=true := by decide

theorem table_complete {i j:Nat} (hi:i<totalStates) (hj:j<totalStates)
    (h:shapeAllowed i j=true) : j∈next[i]! := by
  have cert : ((List.range totalStates).all shapeCheck)=true := by
    change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95].all shapeCheck)=true
    simp only [List.all_cons,List.all_nil,shape_check_0,shape_check_1,shape_check_2,shape_check_3,shape_check_4,shape_check_5,shape_check_6,shape_check_7,shape_check_8,shape_check_9,shape_check_10,shape_check_11,shape_check_12,shape_check_13,shape_check_14,shape_check_15,shape_check_16,shape_check_17,shape_check_18,shape_check_19,shape_check_20,shape_check_21,shape_check_22,shape_check_23,shape_check_24,shape_check_25,shape_check_26,shape_check_27,shape_check_28,shape_check_29,shape_check_30,shape_check_31,shape_check_32,shape_check_33,shape_check_34,shape_check_35,shape_check_36,shape_check_37,shape_check_38,shape_check_39,shape_check_40,shape_check_41,shape_check_42,shape_check_43,shape_check_44,shape_check_45,shape_check_46,shape_check_47,shape_check_48,shape_check_49,shape_check_50,shape_check_51,shape_check_52,shape_check_53,shape_check_54,shape_check_55,shape_check_56,shape_check_57,shape_check_58,shape_check_59,shape_check_60,shape_check_61,shape_check_62,shape_check_63,shape_check_64,shape_check_65,shape_check_66,shape_check_67,shape_check_68,shape_check_69,shape_check_70,shape_check_71,shape_check_72,shape_check_73,shape_check_74,shape_check_75,shape_check_76,shape_check_77,shape_check_78,shape_check_79,shape_check_80,shape_check_81,shape_check_82,shape_check_83,shape_check_84,shape_check_85,shape_check_86,shape_check_87,shape_check_88,shape_check_89,shape_check_90,shape_check_91,shape_check_92,shape_check_93,shape_check_94,shape_check_95,Bool.and_self]
  have h1 := List.all_eq_true.mp cert i (List.mem_range.mpr hi)
  have h2 := List.all_eq_true.mp h1 j (List.mem_range.mpr hj)
  simpa [h] using h2

end Hypertree.Portal.Reuse

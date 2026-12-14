import JointCheck

namespace GroupCutoff.Strategy.Profile.Seven
open Move
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def v0 := node (one 2) (one 3)
def v1 := node (one 3) (one 0)
def v2 := node v0 v1
theorem bad9 : Bad 3 5 v2 :=
  checked nilGood c (by decide +kernel)

def v3 := node (one 1) (one 3)
def v4 := node v3 v1
def v5 := node (one 2) (one 0)
def v6 := node (one 0) (one 0)
def v7 := node v5 v6
def v8 := node v4 v7
theorem bad10 : Bad 4 6 v8 :=
  checked (consGood bad9 nilGood) (u 1 (useAt 0)) (by decide +kernel)

def v9 := node (one 0) (one 3)
def v10 := node v9 v1
def v11 := node v10 v7
def v12 := node (one 1) (one 0)
def v13 := node v12 v6
def v14 := node v13 v13
def v15 := node v11 v14
theorem bad11 : Bad 4 6 v15 :=
  checked nilGood (t (s 3 1 (s 1 1 (s 4 1 (s 8 1 (s 2 1 (a c) (s 2 2 (a c) p)) (s 8 2 (s 2 1 (a c) p) p)) (s 4 2 (s 8 1 (s 2 1 (a c) p) p) p)) (s 4 1 (s 8 1 (s 2 1 (a c) p) p) p)) p)) (by decide +kernel)

def v16 := node v1 v6
def v17 := node v4 v16
theorem bad12 : Bad 4 7 v17 :=
  checked (consGood bad10 (consGood bad11 nilGood)) (t (s 1 1 (s 2 1 (s 4 1 (a c) (s 4 2 (s 0 1 (a (rot [1,0] (useAt 0))) (b (rot [2,1] (useAt 1)))) p)) (s 2 2 (s 4 1 (s 0 1 (a (rot [0] (useAt 0))) (b (rot [1] (useAt 1)))) p) p)) (s 1 2 (s 2 1 (s 4 1 (s 0 1 (a (useAt 0)) (b (useAt 1))) p) p) p))) (by decide +kernel)

def v18 := node v10 v16
def v19 := node v6 v6
def v20 := node v7 v19
def v21 := node v18 v20
theorem bad13 : Bad 5 8 v21 :=
  checked (consGood bad12 nilGood) (u 1 (useAt 0)) (by decide +kernel)

def v22 := node v16 v19
def v23 := node v17 v22
theorem bad14 : Bad 5 9 v23 :=
  checked (consGood bad13 nilGood) (t (s 1 1 (s 2 1 (s 4 1 (s 8 1 (a c) (s 8 2 (a (rot [2,1,0] (useAt 0))) p)) (s 4 2 (s 8 1 (a (rot [1,0] (useAt 0))) p) p)) (s 2 2 (s 4 1 (s 8 1 (a (rot [0] (useAt 0))) p) p) p)) (s 1 2 (s 2 1 (s 4 1 (s 8 1 (a (useAt 0)) p) p) p) p))) (by decide +kernel)

def v24 := node v18 v22
def v25 := node v19 v19
def v26 := node v20 v25
def v27 := node v24 v26
theorem bad15 : Bad 6 10 v27 :=
  checked (consGood bad14 nilGood) (u 1 (useAt 0)) (by decide +kernel)

def v28 := node v2 v13
def v29 := node v19 v13
def v30 := node v28 v29
def v31 := node v13 v19
def v32 := node v25 v31
def v33 := node v30 v32
def v34 := node v29 v25
def v35 := node v31 v25
def v36 := node v34 v35
def v37 := node v33 v36
theorem bad18 : Bad 5 7 v37 :=
  checked nilGood c (by decide +kernel)

def v38 := node v4 v13
def v39 := node v38 v20
def v40 := node v39 v34
def v41 := node v25 v25
def v42 := node v41 v35
def v43 := node v40 v42
def v44 := node v34 v41
def v45 := node v35 v41
def v46 := node v44 v45
def v47 := node v43 v46
theorem bad19 : Bad 6 8 v47 :=
  checked (consGood bad18 nilGood) (u 8 (rot [1,0,1] (useAt 0))) (by decide +kernel)

def v48 := node v17 v31
def v49 := node v48 v35
def v50 := node v32 v35
def v51 := node v49 v50
def v52 := node v41 v41
def v53 := node v50 v52
def v54 := node v51 v53
theorem bad20 : Bad 6 9 v54 :=
  checked (consGood bad19 nilGood) (t (s 5 1 (s 6 1 (s 9 1 (s 10 1 (s 16 1 (s 32 1 (s 64 1 (a c) (s 64 2 (s 4 1 (s 8 1 (a c) (s 0 1 (a (rot [0,2,1,5,4,3] (useAt 0))) p)) (s 8 1 (s 0 1 (a (rot [0,1,5,4,3] (useAt 0))) p) p)) p)) (s 32 2 (s 64 1 (s 4 1 (s 8 1 (a c) (s 0 1 (a (rot [0,2,1,4,3] (useAt 0))) p)) (s 8 1 (s 0 1 (a (rot [0,1,4,3] (useAt 0))) p) p)) p) p)) (s 16 2 (s 32 1 (s 64 1 (s 4 1 (s 8 1 (a c) (s 0 1 (a (rot [0,2,1,3] (useAt 0))) p)) (s 8 1 (s 0 1 (a (rot [0,1,3] (useAt 0))) p) p)) p) p) p)) p) p) p) p)) (by decide +kernel)

def v55 := node v8 v20
def v56 := node v29 v31
def v57 := node v55 v56
theorem bad16 : Bad 5 8 v57 :=
  checked nilGood c (by decide +kernel)

def v58 := node v11 v20
def v59 := node v58 v26
def v60 := node v56 v41
def v61 := node v59 v60
theorem bad17 : Bad 6 9 v61 :=
  checked (consGood bad16 nilGood) (u 2 (useAt 0)) (by decide +kernel)

def v62 := node v17 v20
def v63 := node v62 v26
def v64 := node v63 v50
theorem bad21 : Bad 6 10 v64 :=
  checked (consGood bad20 (consGood bad17 nilGood)) (t (s 3 1 (s 5 1 (s 8 1 (s 16 1 (s 32 1 (s 2 1 (s 4 1 (a c) (s 4 2 (a c) p)) (s 2 2 (s 4 1 (a c) (b (rot [0] (useAt 0)))) p)) (s 32 2 (s 2 1 (s 4 1 (a (rot [4,3,2,1] (useAt 1))) p) p) p)) (s 16 2 (s 32 1 (s 2 1 (s 4 1 (a (rot [3,2,1] (useAt 1))) p) p) p) p)) (s 8 2 (s 16 1 (s 32 1 (s 2 1 (s 4 1 (a (rot [2,1] (useAt 1))) p) p) p) p) p)) p) p)) (by decide +kernel)

def v65 := node v22 v25
def v66 := node v23 v65
theorem bad22 : Bad 6 11 v66 :=
  checked (consGood bad15 (consGood bad21 nilGood)) (t (s 1 1 (s 2 1 (s 4 1 (s 8 1 (s 16 1 (a c) (s 16 2 (a (rot [3,2,1,0] (useAt 0))) p)) (s 8 2 (s 16 1 (a (rot [2,1,0] (useAt 0))) (b (rot [3,2,1,4,3,2] (useAt 1)))) p)) (s 4 2 (s 8 1 (s 16 1 (a (rot [1,0] (useAt 0))) (b (rot [2,1,4,3,2] (useAt 1)))) (b (rot [2,1,3,2] (useAt 1)))) p)) (s 2 2 (s 4 1 (s 8 1 (s 16 1 (a (rot [0] (useAt 0))) (b (rot [1,4,3,2] (useAt 1)))) (b (rot [1,3,2] (useAt 1)))) (b (rot [1,2] (useAt 1)))) p)) (s 1 2 (s 2 1 (s 4 1 (s 8 1 (s 16 1 (a (useAt 0)) (b (rot [4,3,2] (useAt 1)))) (b (rot [3,2] (useAt 1)))) (b (rot [2] (useAt 1)))) (b (useAt 1))) p))) (by decide +kernel)

def v67 := node v24 v65
def v68 := node v26 v41
def v69 := node v67 v68
theorem bad23 : Bad 7 12 v69 :=
  checked (consGood bad22 nilGood) (u 1 (useAt 0)) (by decide +kernel)

def v70 := node v27 v45
def v71 := node v42 v45
def v72 := node v70 v71
theorem bad47 : Bad 7 11 v72 :=
  checked nilGood (t (s 3 1 (s 5 1 (s 8 1 (s 16 1 (s 32 1 (s 64 1 (s 2 1 (s 4 1 (a c) (s 4 2 (a c) p)) (s 4 1 (a c) p)) (s 64 2 (s 2 1 (s 4 1 (a c) p) p) p)) (s 32 2 (s 64 1 (s 2 1 (s 4 1 (a c) p) p) p) p)) (s 16 2 (s 32 1 (s 64 1 (s 2 1 (s 4 1 (a c) p) p) p) p) p)) (s 8 2 (s 16 1 (s 32 1 (s 64 1 (s 2 1 (s 4 1 (a c) p) p) p) p) p) p)) p) p)) (by decide +kernel)

def v73 := node v2 v16
theorem bad0 : Bad 4 7 v73 :=
  checked nilGood c (by decide +kernel)

theorem bad1 : Bad 5 8 v62 :=
  checked (consGood bad0 nilGood) (u 1 (useAt 0)) (by decide +kernel)

def v74 := node v73 v22
theorem bad2 : Bad 5 9 v74 :=
  checked (consGood bad1 nilGood) (t (s 1 1 (s 2 1 (s 4 1 (s 8 1 (a c) (s 8 2 (s 0 1 (a c) (s 0 2 (a (rot [2,1,0] (useAt 0))) p)) p)) (s 4 2 (s 8 1 (s 0 1 (a c) (s 0 2 (a (rot [1,0] (useAt 0))) p)) p) p)) (s 2 2 (s 4 1 (s 8 1 (s 0 1 (a c) (s 0 2 (a (rot [0] (useAt 0))) p)) p) p) p)) (s 1 2 (s 2 1 (s 4 1 (s 8 1 (s 0 1 (a c) (s 0 2 (a (useAt 0)) p)) p) p) p) p))) (by decide +kernel)

def v75 := node (one 3) (one 3)
def v76 := node v75 v1
def v77 := node v76 v16
def v78 := node v77 v22
def v79 := node v78 v26
def v80 := node v35 v35
def v81 := node v79 v80
theorem bad28 : Bad 6 10 v81 :=
  checked (consGood bad2 nilGood) (t (s 3 1 (s 4 1 (s 8 1 (s 16 1 (s 32 1 (s 1 1 (s 2 1 (a c) (s 2 2 (a c) (s 0 1 (a c) (s 0 2 (a c) (s 0 3 (a (u 3 (useAt 0))) p))))) (s 2 1 (a (u 3 (useAt 0))) (s 2 2 (s 0 1 (a c) (s 0 2 (a c) (s 0 3 (a (u 3 (useAt 0))) p))) (s 0 1 (a c) (s 0 2 (a (u 3 (useAt 0))) p))))) (s 32 2 (s 1 1 (s 2 1 (s 0 1 (a c) (s 0 2 (a c) (s 0 3 (a c) p))) (s 2 2 (s 0 1 (a c) p) p)) p) p)) (s 16 2 (s 32 1 (s 1 1 (s 2 1 (s 0 1 (a c) (s 0 2 (a c) (s 0 3 (a c) p))) (s 2 2 (s 0 1 (a c) p) p)) p) p) p)) (s 8 2 (s 16 1 (s 32 1 (s 1 1 (s 2 1 (s 0 1 (a c) (s 0 2 (a c) (s 0 3 (a c) p))) (s 2 2 (s 0 1 (a c) p) p)) p) p) p) p)) (s 4 2 (s 8 1 (s 16 1 (s 32 1 (s 1 1 (s 2 1 (s 0 1 (a c) (s 0 2 (a c) (s 0 3 (a c) p))) (s 2 2 (s 0 1 (a c) p) p)) p) p) p) p) p)) p)) (by decide +kernel)

def v82 := node v74 v26
def v83 := node v82 v80
def v84 := node v68 v52
def v85 := node v83 v84
theorem bad29 : Bad 7 11 v85 :=
  checked (consGood bad28 nilGood) (u 1 (useAt 0)) (by decide +kernel)

def v86 := node v73 v31
def v87 := node v86 v35
def v88 := node v87 v50
theorem bad24 : Bad 6 9 v88 :=
  checked nilGood c (by decide +kernel)

def v89 := node v49 v68
def v90 := node v89 v53
theorem bad25 : Bad 7 10 v90 :=
  checked (consGood bad24 nilGood) (u 2 (useAt 0)) (by decide +kernel)

def v91 := node (one 0) (one 2)
def v92 := node (one 2) (one 1)
def v93 := node v91 v92
def v94 := node v93 v16
def v95 := node v94 v22
def v96 := node v95 v65
def v97 := node v96 v45
def v98 := node v45 v52
def v99 := node v97 v98
def v100 := node v52 v45
def v101 := node v100 v98
def v102 := node v99 v101
theorem bad26 : Bad 7 10 v102 :=
  checked nilGood (t (s 3 1 (s 5 1 (s 192 1 (s 2 1 (s 4 1 (s 8 1 (s 16 1 (s 32 1 (s 64 1 (a c) (s 64 2 (s 128 1 (a c) (s 128 2 (a c) p)) (s 128 1 (a c) p))) (s 32 2 (s 64 1 (s 128 1 (a c) p) p) p)) (s 16 2 (s 32 1 (s 64 1 (s 128 1 (a c) p) p) p) p)) (s 8 2 (s 16 1 (s 32 1 (s 64 1 (s 128 1 (a c) p) p) p) p) p)) (s 8 1 (s 16 1 (s 32 1 (s 64 1 (s 128 1 (a c) p) p) p) p) p)) (s 4 1 (s 8 1 (s 16 1 (s 32 1 (s 64 1 (s 128 1 (a c) p) p) p) p) p) p)) p) p) p)) (by decide +kernel)

def v103 := node v23 v26
theorem bad3 : Bad 6 10 v103 :=
  checked (consGood bad2 nilGood) (u 1 (useAt 0)) (by decide +kernel)

def v104 := node v74 v35
def v105 := node v104 v45
def v106 := node v105 v71
theorem bad27 : Bad 7 11 v106 :=
  checked (consGood bad25 (consGood bad26 (consGood bad3 nilGood))) (t (s 3 1 (s 5 1 (s 2 1 (s 4 1 (s 8 1 (s 16 1 (s 32 1 (s 64 1 (a c) (s 64 2 (s 0 1 (a c) (s 0 2 (a (rot [5,4,3,2,1] (useAt 0))) (b (rot [0,1,2,3,4,5,6] (useAt 1))))) p)) (s 32 2 (s 64 1 (s 0 1 (a c) (s 0 2 (a (rot [4,3,2,1] (useAt 0))) (b (rot [0,1,2,3,4,6,5,6] (useAt 1))))) p) p)) (s 16 2 (s 32 1 (s 64 1 (s 0 1 (a c) (s 0 2 (a (rot [3,2,1] (useAt 0))) (b (rot [0,1,2,3,5,4,6,5,6] (useAt 1))))) p) p) p)) (s 8 2 (s 16 1 (s 32 1 (s 64 1 (s 0 1 (a c) (s 0 2 (a (rot [2,1] (useAt 0))) (b (rot [0,1,2,4,3,5,4,6,5,6] (useAt 1))))) p) p) p) p)) (s 8 1 (s 16 1 (s 32 1 (s 64 1 (s 0 1 (a c) (s 0 2 (a (u 5 (useAt 2))) p)) p) p) p) p)) (s 4 1 (s 8 1 (s 16 1 (s 32 1 (s 64 1 (s 0 1 (a c) (s 0 2 (a (u 3 (useAt 2))) p)) p) p) p) p) p)) p) p)) (by decide +kernel)

def v107 := node v23 v35
def v108 := node v107 v80
def v109 := node v80 v52
def v110 := node v108 v109
def v111 := node v110 v101
theorem bad50 : Bad 7 11 v111 :=
  checked nilGood (t (s 3 1 (s 5 1 (s 10 1 (s 12 1 (s 16 1 (s 32 1 (s 64 1 (s 128 1 (s 8 1 (a c) (s 2 1 (a c) (s 4 1 (a c) (s 0 1 (a c) p)))) (s 128 2 (s 8 1 (s 2 1 (s 4 1 (a c) (s 0 1 (a c) p)) (s 4 1 (s 0 1 (a c) p) p)) (s 2 1 (s 4 1 (s 0 1 (a c) p) p) p)) p)) (s 64 2 (s 128 1 (s 8 1 (s 2 1 (s 4 1 (a c) (s 0 1 (a c) p)) (s 4 1 (s 0 1 (a c) p) p)) (s 2 1 (s 4 1 (s 0 1 (a c) p) p) p)) p) p)) (s 32 2 (s 64 1 (s 128 1 (s 8 1 (s 2 1 (s 4 1 (a c) (s 0 1 (a c) p)) (s 4 1 (s 0 1 (a c) p) p)) (s 2 1 (s 4 1 (s 0 1 (a c) p) p) p)) p) p) p)) (s 16 2 (s 32 1 (s 64 1 (s 128 1 (s 8 1 (s 2 1 (s 4 1 (a c) (s 0 1 (a c) p)) (s 4 1 (s 0 1 (a c) p) p)) (s 2 1 (s 4 1 (s 0 1 (a c) p) p) p)) p) p) p) p)) (s 16 1 (s 32 1 (s 64 1 (s 128 1 (s 8 1 (s 4 1 (s 2 1 (s 0 1 (a c) p) p) p) p) p) p) p) p)) (s 12 1 (s 16 1 (s 32 1 (s 64 1 (s 128 1 (s 8 1 (s 2 1 (s 4 1 (s 0 1 (a c) p) p) p) p) p) p) p) p) p)) p) p)) (by decide +kernel)

def v112 := node v21 v26
def v113 := node v112 v68
def v114 := node v113 v53
theorem bad30 : Bad 7 11 v114 :=
  checked (consGood bad21 nilGood) (u 2 (useAt 0)) (by decide +kernel)

def v115 := node v62 v35
def v116 := node v32 v41
def v117 := node v115 v116
def v118 := node v117 v100
def v119 := node v42 v52
def v120 := node v119 v98
def v121 := node v118 v120
theorem bad36 : Bad 7 10 v121 :=
  checked nilGood (t (s 9 1 (s 6 1 (s 20 1 (s 3 1 (s 32 1 (s 64 1 (s 128 1 (s 8 1 (s 16 1 (a c) (s 16 2 (a c) p)) (s 16 1 (a c) p)) (s 128 2 (s 8 1 (s 16 1 (a c) p) p) p)) (s 64 2 (s 128 1 (s 8 1 (s 16 1 (a c) p) p) p) p)) (s 32 2 (s 64 1 (s 128 1 (s 8 1 (s 16 1 (a c) p) p) p) p) p)) p) p) p) p)) (by decide +kernel)

def v122 := node v49 v45
def v123 := node v122 v53
def v124 := node v116 v45
def v125 := node v52 v52
def v126 := node v124 v125
def v127 := node v123 v126
theorem bad33 : Bad 7 10 v127 :=
  checked nilGood (t (s 5 1 (s 10 1 (s 17 1 (s 18 1 (s 32 1 (s 64 1 (s 128 1 (s 4 1 (s 8 1 (a c) (s 16 1 (a c) p)) (s 8 1 (s 16 1 (a c) p) p)) (s 128 2 (s 4 1 (s 8 1 (s 16 1 (a c) p) p) p) p)) (s 64 2 (s 128 1 (s 4 1 (s 8 1 (s 16 1 (a c) p) p) p) p) p)) (s 32 2 (s 64 1 (s 128 1 (s 4 1 (s 8 1 (s 16 1 (a c) p) p) p) p) p) p)) (s 4 1 (s 16 1 (s 32 1 (s 64 1 (s 128 1 (s 0 1 (s 8 1 (a c) p) p) p) p) p) p) p)) (s 18 1 (s 8 1 (s 16 1 (s 32 1 (s 64 1 (s 128 1 (s 0 1 (s 4 1 (a c) p) p) p) p) p) p) p) p)) p) p)) (by decide +kernel)

def v128 := node v55 v35
def v129 := node v128 v36
def v130 := node v129 v53
theorem bad34 : Bad 6 9 v130 :=
  checked nilGood c (by decide +kernel)

def v131 := node v58 v35
def v132 := node v131 v68
def v133 := node v36 v52
def v134 := node v132 v133
def v135 := node v53 v125
def v136 := node v134 v135
theorem bad35 : Bad 7 10 v136 :=
  checked (consGood bad34 nilGood) (u 4 (useAt 0)) (by decide +kernel)

def v137 := node v76 v7
def v138 := node v137 v20
def v139 := node v138 v34
def v140 := node v139 v42
def v141 := node v140 v124
theorem bad31 : Bad 6 9 v141 :=
  checked nilGood c (by decide +kernel)

def v142 := node v2 v7
def v143 := node v142 v20
def v144 := node v143 v26
def v145 := node v144 v44
def v146 := node v145 v100
def v147 := node v116 v52
def v148 := node v147 v98
def v149 := node v146 v148
theorem bad32 : Bad 7 10 v149 :=
  checked (consGood bad31 nilGood) (u 8 (rot [1,0,1,3] (useAt 0))) (by decide +kernel)

def v150 := node v11 v31
def v151 := node v150 v34
def v152 := node v151 v42
def v153 := node v152 v124
theorem bad38 : Bad 6 8 v153 :=
  checked nilGood (t (s 9 1 (s 6 1 (s 20 1 (s 3 1 (s 8 1 (s 32 1 (s 64 1 (s 16 1 (a c) (s 16 2 (a c) p)) (s 64 2 (s 16 1 (a c) p) p)) (s 32 2 (s 64 1 (s 16 1 (a c) p) p) p)) (s 32 1 (s 64 1 (s 16 1 (a c) p) p) p)) p) p) p) p)) (by decide +kernel)

def v154 := node v137 v31
def v155 := node v154 v56
theorem bad37 : Bad 5 8 v155 :=
  checked nilGood (t (s 3 1 (s 5 1 (s 8 1 (s 16 1 (s 2 1 (s 4 1 (a c) (s 4 2 (s 0 1 (a c) (s 0 2 (a c) p)) p)) (s 4 1 (s 0 1 (a c) (s 0 2 (a c) p)) p)) (s 16 2 (s 2 1 (s 4 1 (s 0 1 (a c) (s 0 2 (a c) p)) p) p) p)) (s 8 2 (s 16 1 (s 2 1 (s 4 1 (s 0 1 (a c) (s 0 2 (a c) p)) p) p) p) p)) p) p)) (by decide +kernel)

def v156 := node (one 2) (one 2)
def v157 := node v156 v5
def v158 := node v157 v13
def v159 := node v12 v12
def v160 := node v159 v19
def v161 := node v158 v160
def v162 := node v161 v35
def v163 := node (one 0) (one 1)
def v164 := node v163 v6
def v165 := node v164 v13
def v166 := node v165 v25
def v167 := node v166 v41
def v168 := node v162 v167
def v169 := node v168 v133
theorem bad41 : Bad 5 6 v169 :=
  checked nilGood c (by decide +kernel)

def v170 := node (one 1) (one 2)
def v171 := node v170 v5
def v172 := node v171 v13
def v173 := node v172 v160
def v174 := node v173 v35
def v175 := node v174 v68
def v176 := node v167 v52
def v177 := node v175 v176
def v178 := node v133 v125
def v179 := node v177 v178
theorem bad42 : Bad 6 7 v179 :=
  checked (consGood bad41 nilGood) (u 4 (useAt 0)) (by decide +kernel)

def v180 := node v156 v92
def v181 := node v180 v13
def v182 := node v181 v31
def v183 := node v182 v35
def v184 := node v183 v60
def v185 := node v184 v133
theorem bad39 : Bad 5 6 v185 :=
  checked nilGood c (by decide +kernel)

def v186 := node v170 v92
def v187 := node v186 v13
def v188 := node v187 v31
def v189 := node v188 v35
def v190 := node v189 v68
def v191 := node v60 v52
def v192 := node v190 v191
def v193 := node v192 v178
theorem bad40 : Bad 6 7 v193 :=
  checked (consGood bad39 nilGood) (u 4 (useAt 0)) (by decide +kernel)

def v194 := node v186 v16
def v195 := node v194 v20
def v196 := node v195 v35
def v197 := node v196 v45
def v198 := node v197 v53
def v199 := node v71 v125
def v200 := node v198 v199
theorem bad43 : Bad 6 8 v200 :=
  checked (consGood bad42 (consGood bad40 nilGood)) (t (s 5 1 (s 192 1 (s 18 1 (s 10 1 (s 9 1 (s 32 1 (s 4 1 (s 16 1 (s 8 1 (s 64 1 (a c) (s 64 2 (s 128 1 (a c) (s 128 2 (a c) (s 0 1 (a c) p))) (s 0 1 (s 128 1 (a c) (s 128 2 (a c) p)) (s 128 1 (a c) p)))) (s 64 1 (s 128 1 (a c) (s 128 2 (a c) p)) (s 64 2 (s 128 1 (a c) p) p))) (s 16 2 (s 8 1 (s 64 1 (s 128 1 (a c) (s 128 2 (a c) p)) (s 64 2 (s 128 1 (a c) p) p)) (s 64 1 (s 128 1 (a c) p) p)) (s 8 1 (s 64 1 (s 128 1 (a c) p) p) p))) (s 8 1 (s 16 1 (s 64 1 (s 128 1 (a c) (s 128 2 (a c) p)) (s 64 2 (s 128 1 (a c) p) p)) (s 16 2 (s 64 1 (s 128 1 (a c) p) p) p)) (s 16 1 (s 64 1 (s 128 1 (a c) p) p) p))) (s 32 2 (s 4 1 (s 16 1 (s 64 1 (s 128 1 (s 8 1 (a c) (s 0 1 (a c) p)) (s 128 2 (s 8 1 (s 0 1 (a (rot [4,3,2,6,5,4,6] (useAt 0))) p) p) p)) (s 64 2 (s 8 1 (s 128 1 (s 0 1 (a (rot [4,3,2,5,4,6] (useAt 0))) p) p) p) p)) (s 16 2 (s 8 1 (s 64 1 (s 128 1 (s 0 1 (a (rot [4,3,2,4] (useAt 1))) p) p) p) p) p)) p) p)) (s 32 1 (s 8 1 (s 16 1 (s 64 1 (s 128 1 (a c) p) p) p) p) p)) p) p) p) p)) (by decide +kernel)

def v201 := node v154 v35
def v202 := node v201 v60
def v203 := node v202 v53
theorem bad44 : Bad 6 9 v203 :=
  checked (consGood bad38 (consGood bad37 (consGood bad43 nilGood))) (t (s 5 1 (s 18 1 (s 10 1 (s 9 1 (s 32 1 (s 64 1 (s 4 1 (s 16 1 (a (rot [2,1] (useAt 0))) (s 16 2 (s 8 1 (s 0 1 (a c) (s 0 2 (a c) (s 0 3 (a c) p))) (s 0 1 (a c) p)) (s 8 1 (s 0 1 (a (u 18 (useAt 1))) p) p))) (s 8 1 (s 16 1 (s 0 1 (a c) (s 0 2 (a c) (s 0 3 (a c) p))) (s 16 2 (s 0 1 (a (u 5 (rot [1] (useAt 1)))) p) p)) (s 16 1 (s 0 1 (a (u 5 (useAt 1))) p) p))) (s 64 2 (s 4 1 (s 16 1 (s 8 1 (s 0 1 (a c) (s 0 2 (a c) (b (rot [0,1,2,3,4,5,6] (useAt 2))))) p) p) p) p)) (s 32 2 (s 64 1 (s 4 1 (s 16 1 (s 8 1 (s 0 1 (a c) (s 0 2 (a c) (b (rot [0,1,2,3,4,6,5,6] (useAt 2))))) p) p) p) p) p)) (s 32 1 (s 64 1 (s 8 1 (s 16 1 (s 4 1 (s 0 1 (a c) (s 0 2 (a (u 5 (useAt 1))) p)) (s 0 1 (a (u 5 (useAt 1))) p)) p) p) p) p)) p) p) p)) (by decide +kernel)

def v204 := node v142 v31
def v205 := node v204 v35
def v206 := node v205 v68
def v207 := node v206 v191
def v208 := node v207 v135
theorem bad45 : Bad 7 10 v208 :=
  checked (consGood bad44 nilGood) (u 4 (useAt 0)) (by decide +kernel)

def v209 := node v73 v20
def v210 := node v209 v26
def v211 := node v210 v45
def v212 := node v211 v124
def v213 := node v212 v199
theorem bad46 : Bad 7 11 v213 :=
  checked (consGood bad36 (consGood bad33 (consGood bad35 (consGood bad32 (consGood bad45 (consGood bad28 nilGood)))))) (t (s 9 1 (s 18 1 (s 5 1 (s 6 1 (s 32 1 (s 64 1 (s 128 1 (s 8 1 (s 16 1 (a c) (s 16 2 (s 4 1 (a c) (s 0 1 (a c) (s 0 2 (a (rot [0,1,3] (useAt 0))) p))) (s 4 1 (s 0 1 (a c) p) p))) (s 8 2 (s 16 1 (s 4 1 (a c) (s 0 1 (a c) (s 0 2 (a (rot [1] (useAt 0))) p))) (s 16 2 (s 4 1 (s 0 1 (a c) (s 0 2 (a (rot [2,3] (useAt 1))) p)) p) p)) (s 4 1 (s 16 1 (s 0 1 (a c) p) p) p))) (s 128 2 (s 8 1 (s 16 1 (s 4 1 (a (rot [6,5,4,3,2] (useAt 2))) (s 0 1 (a (rot [0,1,6,5,4,3,4] (useAt 3))) p)) (s 16 2 (s 4 1 (s 0 1 (a (rot [0,6,5,4,3,2,4,3] (useAt 4))) p) p) p)) (s 8 2 (s 16 1 (s 4 1 (s 0 1 (a (rot [6,5,4,3,2,3] (useAt 4))) p) p) p) p)) p)) (s 64 2 (s 128 1 (s 8 1 (s 16 1 (s 4 1 (a (rot [5,4,3,2] (useAt 2))) (s 0 1 (a (rot [0,1,5,4,3,4] (useAt 3))) p)) (s 16 2 (s 4 1 (s 0 1 (a (rot [0,5,4,3,2,4,3] (useAt 4))) p) p) p)) (s 8 2 (s 16 1 (s 4 1 (s 0 1 (a (rot [5,4,3,2,3] (useAt 4))) p) p) p) p)) p) p)) (s 32 2 (s 64 1 (s 128 1 (s 8 1 (s 16 1 (s 4 1 (a (rot [4,3,2] (useAt 2))) (s 0 1 (a (rot [0,1,4,3,4] (useAt 3))) p)) (s 16 2 (s 4 1 (s 0 1 (a (rot [0,4,3,2,4,3] (useAt 4))) p) p) p)) (s 8 2 (s 16 1 (s 4 1 (s 0 1 (a (rot [4,3,2,3] (useAt 4))) p) p) p) p)) p) p) p)) (b (u 13 (useAt 5)))) (b (u 11 (rot [1] (useAt 5))))) p) p)) (by decide +kernel)

def v214 := node v82 v68
def v215 := node v214 v71
theorem bad51 : Bad 7 12 v215 :=
  checked (consGood bad47 (consGood bad29 (consGood bad27 (consGood bad50 (consGood bad30 (consGood bad46 nilGood)))))) (t (s 3 1 (s 5 1 (s 8 1 (s 16 1 (s 32 1 (s 64 1 (s 2 1 (s 4 1 (a c) (s 4 2 (a (rot [1] (useAt 0))) (b (rot [2,1,0] (forget (useAt 1)))))) (s 2 2 (s 4 1 (a (useAt 0)) (s 4 2 (s 0 1 (a (useAt 2)) (b (rot [0,1,2] (useAt 3)))) p)) (b (rot [1,0] (forget (useAt 1)))))) (s 64 2 (s 2 1 (s 4 1 (a (rot [5,4,3,2,1] (useAt 4))) (b (rot [0,2,6,5,4] (useAt 5)))) (b (rot [0,6,5,4] (useAt 5)))) p)) (s 32 2 (s 64 1 (s 2 1 (s 4 1 (a (rot [4,3,2,1] (useAt 4))) (b (rot [0,2,5,4] (useAt 5)))) (b (rot [0,5,4] (useAt 5)))) p) p)) (s 16 2 (s 32 1 (s 64 1 (s 2 1 (s 4 1 (a (rot [3,2,1] (useAt 4))) (b (rot [0,2,4] (useAt 5)))) (b (rot [0,4] (useAt 5)))) p) p) p)) (s 8 2 (s 16 1 (s 32 1 (s 64 1 (s 2 1 (s 4 1 (a (rot [2,1] (useAt 4))) (b (rot [0,2] (useAt 5)))) (b (rot [0] (useAt 5)))) p) p) p) p)) p) p)) (by decide +kernel)

def v216 := node v74 v65
def v217 := node v65 v41
def v218 := node v216 v217
theorem bad66 : Bad 7 13 v218 :=
  checked (consGood bad23 (consGood bad51 nilGood)) (t (s 1 1 (s 2 1 (s 4 1 (s 8 1 (s 16 1 (s 32 1 (a c) (s 32 2 (a (rot [4,3,2,1,0] (useAt 0))) p)) (s 16 2 (s 32 1 (a (rot [3,2,1,0] (useAt 0))) (b (rot [4,3,2,1,5,4,3,2] (useAt 1)))) p)) (s 8 2 (s 16 1 (s 32 1 (a (rot [2,1,0] (useAt 0))) (b (rot [3,2,1,5,4,3,2] (useAt 1)))) (b (rot [3,2,1,4,3,2] (useAt 1)))) p)) (s 4 2 (s 8 1 (s 16 1 (s 32 1 (a (rot [1,0] (useAt 0))) (b (rot [2,1,5,4,3,2] (useAt 1)))) (b (rot [2,1,4,3,2] (useAt 1)))) (b (rot [2,1,3,2] (useAt 1)))) p)) (s 2 2 (s 4 1 (s 8 1 (s 16 1 (s 32 1 (a (rot [0] (useAt 0))) (b (rot [1,5,4,3,2] (useAt 1)))) (b (rot [1,4,3,2] (useAt 1)))) (b (rot [1,3,2] (useAt 1)))) (b (rot [1,2] (useAt 1)))) p)) (s 1 2 (s 2 1 (s 4 1 (s 8 1 (s 16 1 (s 32 1 (a (useAt 0)) (b (rot [5,4,3,2] (useAt 1)))) (b (rot [4,3,2] (useAt 1)))) (b (rot [3,2] (useAt 1)))) (b (rot [2] (useAt 1)))) (b (useAt 1))) p))) (by decide +kernel)

end GroupCutoff.Strategy.Profile.Seven

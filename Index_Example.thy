theory Index_Example
  imports Rotated_Projections
begin

section \<open>A unital channel with multiplicative index $2d-2$\<close>

lemma outer_axis_commutes:
  fixes u :: "complex ^ 'd::finite"
  shows "outer (axis a 1) (axis b 1) ** outer u u = outer u u ** outer (axis a 1) (axis b 1) \<longleftrightarrow>
    (\<forall>p q. (if p = a then u $ b * cnj (u $ q) else 0) = (if q = b then u $ p * cnj (u $ a) else 0))"
proof -
  have "(outer (axis a 1) (axis b 1) ** outer u u) $ p $ q = (if p = a then u $ b * cnj (u $ q) else 0)" for p q
    by (simp add: matrix_matrix_mult_def outer_def axis_def if_distrib[of cnj] if_distrib[of "\<lambda>x. _ * x"] if_distrib[of "\<lambda>x. x * _"] cong: if_cong)
  moreover have "(outer u u ** outer (axis a 1) (axis b 1)) $ p $ q = (if q = b then u $ p * cnj (u $ a) else 0)" for p q
    by (simp add: matrix_matrix_mult_def outer_def axis_def if_distrib[of cnj] if_distrib[of "\<lambda>x. _ * x"] if_distrib[of "\<lambda>x. x * _"] cong: if_cong)
  ultimately show ?thesis by (simp add: vec_eq_iff)
qed

lemma commutes_with_outer_diagonal:
  fixes u :: "complex ^ 'd::finite"
  assumes c: "X ** outer u u = outer u u ** X" and X: "\<And>p q. p \<noteq> q \<Longrightarrow> X $ p $ q = 0" and u: "u $ a \<noteq> 0" "u $ b \<noteq> 0"
  shows "X $ a $ a = X $ b $ b"
proof -
  have X': "X $ p $ q = (if p = q then X $ p $ p else 0)" for p q using X by simp
  have "(X ** outer u u) $ a $ b = X $ a $ a * (u $ a * cnj (u $ b))"
    unfolding matrix_matrix_mult_def outer_def vec_lambda_beta by (subst X') (simp add: if_distrib[of "\<lambda>x. x * _"] cong: if_cong)
  moreover have "(outer u u ** X) $ a $ b = u $ a * cnj (u $ b) * X $ b $ b"
    unfolding matrix_matrix_mult_def outer_def vec_lambda_beta by (subst X') (simp add: if_distrib[of "\<lambda>x. _ * x"] cong: if_cong)
  ultimately show ?thesis using c u by simp
qed

theorem cyclic_example:
  assumes d: "2 \<le> CARD('d::finite)"
  shows "\<exists>W e :: complex ^ 'd ^ 'd. channel (cut_then_rotate W e) \<and> unital (cut_then_rotate W e) \<and>
    (\<forall>k<2 * CARD('d) - 2. commutant (power_system (cut_then_rotate W e) (Suc k)) \<subset> commutant (power_system (cut_then_rotate W e) k)) \<and>
    commutant (power_system (cut_then_rotate W e) (2 * CARD('d) - 2)) = mspace.span {mat 1}"
proof -
  define D where "D = CARD('d) - 1"
  have D: "1 \<le> D" "CARD('d) = Suc D" using d by (simp_all add: D_def)
  obtain h :: "nat \<Rightarrow> 'd" where h: "bij_betw h {0..<CARD('d)} UNIV" using ex_bij_betw_nat_finite[of "UNIV :: 'd set"] by auto
  have hi: "h i = h j \<longleftrightarrow> i = j" if "i \<le> D" "j \<le> D" for i j
    using bij_betw_imp_inj_on[OF h] that D(2) by (auto simp: inj_on_def)
  have hs: "\<exists>i\<le>D. a = h i" for a
  proof -
    have "a \<in> h ` {0..<CARD('d)}" using bij_betw_imp_surj_on[OF h] by simp
    thus ?thesis unfolding D(2) by (auto simp: less_Suc_eq_le)
  qed
  define W :: "complex ^ 'd ^ 'd" where "W = (\<chi> a b. if a = h 0 then (if b = h (D - 1) then 3/5 else 0) - (if b = h D then 4/5 else 0)
    else if a = h D then (if b = h (D - 1) then 4/5 else 0) + (if b = h D then 3/5 else 0)
    else (if \<exists>i<D. a = h i \<and> 0 < i \<and> b = h (i - 1) then 1 else 0))"
  have W0: "W $ h 0 $ b = (if b = h (D - 1) then 3/5 else 0) - (if b = h D then 4/5 else 0)" for b by (simp add: W_def)
  have WD: "W $ h D $ b = (if b = h (D - 1) then 4/5 else 0) + (if b = h D then 3/5 else 0)" for b using D hi[of D 0] by (simp add: W_def)
  have Wi: "W $ h i $ b = (if b = h (i - 1) then 1 else 0)" if i: "0 < i" "i < D" for i b
  proof -
    have "(\<exists>j<D. h i = h j \<and> 0 < j \<and> b = h (j - 1)) \<longleftrightarrow> b = h (i - 1)" using i hi by (auto intro: exI[of _ i])
    moreover have "h i \<noteq> h 0" "h i \<noteq> h D" using i hi[of i 0] hi[of i D] by simp_all
    ultimately show ?thesis by (simp add: W_def)
  qed
  have sm: "(\<Sum>b\<in>UNIV. (if b = a then c else 0) * f b) = c * f a" for a :: 'd and c :: complex and f by (simp add: if_distrib[of "\<lambda>x. x * _"] cong: if_cong)
  have act: "(W *v x) $ h 0 = 3/5 * x $ h (D - 1) - 4/5 * x $ h D" "(W *v x) $ h D = 4/5 * x $ h (D - 1) + 3/5 * x $ h D"
    "\<And>i. 0 < i \<Longrightarrow> i < D \<Longrightarrow> (W *v x) $ h i = x $ h (i - 1)" for x
    unfolding matrix_vector_mult_def vec_lambda_beta W0 WD by (simp_all only: left_diff_distrib distrib_right sum_subtractf sum.distrib sm Wi mult_1_left)
  have rows: "(W ** adj W) $ a $ b = cnj ((W *v (\<chi> c. cnj (W $ a $ c))) $ b)" for a b
    by (simp add: matrix_matrix_mult_def matrix_vector_mult_def adj_def mult.commute)
  have WW: "W ** adj W = mat 1"
  proof -
    have "(W ** adj W) $ h i $ h j = (if i = j then 1 else 0)" if ij: "i \<le> D" "j \<le> D" for i j
    proof -
      let ?y = "\<chi> c. cnj (W $ h i $ c)"
      have y: "?y $ h m = (if i = 0 then (if m = D - 1 then 3/5 else 0) - (if m = D then 4/5 else 0)
        else if i = D then (if m = D - 1 then 4/5 else 0) + (if m = D then 3/5 else 0) else if m = i - 1 then 1 else 0)" if m: "m \<le> D" for m
      proof -
        have e: "h m = h (D - 1) \<longleftrightarrow> m = D - 1" "h m = h D \<longleftrightarrow> m = D" "h m = h (i - 1) \<longleftrightarrow> m = i - 1" using hi m ij(1) by simp_all
        consider "i = 0" | "i = D" "i \<noteq> 0" | "0 < i" "i < D" using ij(1) by linarith
        thus ?thesis
        proof cases
          case 1 show ?thesis unfolding vec_lambda_beta 1 W0 e by simp
        next
          case 2 show ?thesis unfolding vec_lambda_beta 2(1) WD e using 2 by simp
        next
          case 3 show ?thesis unfolding vec_lambda_beta Wi[OF 3] e using 3 by simp
        qed
      qed
      consider "j = 0" | "j = D" "j \<noteq> 0" | "0 < j" "j < D" using ij(2) by linarith
      thus ?thesis
      proof cases
        case 1
        have "(W ** adj W) $ h i $ h j = cnj (3/5 * ?y $ h (D - 1) - 4/5 * ?y $ h D)" unfolding rows 1 act ..
        thus ?thesis unfolding y[OF diff_le_self] y[OF order_refl] using D(1) ij(1) 1 by auto
      next
        case 2
        have "(W ** adj W) $ h i $ h j = cnj (4/5 * ?y $ h (D - 1) + 3/5 * ?y $ h D)" unfolding rows 2(1) act ..
        thus ?thesis unfolding y[OF diff_le_self] y[OF order_refl] using D(1) ij(1) 2 by auto
      next
        case 3
        have j': "j - 1 \<le> D" using 3 by simp
        have "(W ** adj W) $ h i $ h j = cnj (?y $ h (j - 1))" unfolding rows act(3)[OF 3] ..
        thus ?thesis unfolding y[OF j'] using D(1) ij(1) 3 by auto
      qed
    qed
    hence "(W ** adj W) $ a $ b = mat 1 $ a $ b" for a b using hs[of a] hs[of b] hi by (auto simp: mat_def)
    thus ?thesis by (simp add: vec_eq_iff)
  qed
  define v where "v i = matrix_power W i *v axis (h 0) 1" for i
  have v0: "v 0 = axis (h 0) 1" and vS: "v (Suc i) = W *v v i" for i by (simp_all add: v_def matrix_vector_mul_assoc)
  have vn: "cinner (v i) (v i) = 1" for i
  proof (induction i)
    case 0 show ?case unfolding v0 by (simp add: cinner_def axis_def if_distrib[of cnj] if_distrib[of "\<lambda>x. _ * x"] cong: if_cong)
  next
    case (Suc i)
    have "adj W ** W = mat 1" using WW by (simp only: matrix_left_right_inverse)
    thus ?case unfolding vS cinner_through_product[of _ "\<lambda>_ :: unit. W" "()" "()", symmetric] using Suc by simp
  qed
  have v1: "v i $ h m = (if m = i then 1 else 0)" if "i < D" "m \<le> D" for i m using that
  proof (induction i arbitrary: m)
    case 0 thus ?case using hi[of m 0] by (auto simp: v0 axis_def)
  next
    case (Suc i)
    consider "m = 0" | "m = D" | "0 < m" "m < D" using Suc(3) by linarith
    thus ?case using Suc(2) by cases (auto simp: vS act Suc.IH)
  qed
  have v2: "v (D + j) $ h m = (if m = j then 3/5 else 0)" if "j \<le> m" "m < D" for j m using that
  proof (induction j arbitrary: m)
    case 0
    obtain D' where D': "D = Suc D'" using D(1) by (cases D) auto
    have "v D $ h m = (W *v v D') $ h m" by (simp add: D' vS)
    thus ?case using 0 D' by (cases "m = 0") (auto simp: act v1)
  next
    case (Suc j)
    hence "v (D + Suc j) $ h m = v (D + j) $ h (m - 1)" by (simp add: vS act)
    also have "\<dots> = (if m - 1 = j then 3/5 else 0)" using Suc by (intro Suc.IH) simp_all
    finally show ?case using Suc(2) by auto
  qed
  have v3: "\<exists>m\<le>D. (m < j \<or> m = D) \<and> v (D + j) $ h m \<noteq> 0" if j: "j < D" for j
  proof (rule ccontr)
    assume n: "\<not> ?thesis"
    have "v (D + j) $ a = (if a = h j then 3/5 else 0)" for a
    proof -
      obtain m where m: "m \<le> D" "a = h m" using hs by blast
      have e: "h m = h j \<longleftrightarrow> m = j" using hi m j by simp
      show ?thesis
      proof (cases "m < j \<or> m = D")
        case True thus ?thesis using n m e j by auto
      next
        case False thus ?thesis unfolding m(2) e using m(1) by (intro v2) auto
      qed
    qed
    hence "cinner (v (D + j)) (v (D + j)) = 9/25" by (simp add: cinner_def if_distrib[of cnj] if_distrib[of "\<lambda>x. _ * x"] cong: if_cong)
    thus False using vn[of "D + j"] by simp
  qed
  let ?C = "\<lambda>k. commutant (power_system (cut_then_rotate W (outer (axis (h 0) 1) (axis (h 0) 1))) k)"
  have v00: "cinner (axis (h 0) 1 :: complex ^ 'd) (axis (h 0) 1) = 1" using vn[of 0] by (simp only: v0)
  have C: "X \<in> ?C k \<longleftrightarrow> (\<forall>i<k. X ** outer (v i) (v i) = outer (v i) (v i) ** X)" for X k
    unfolding v_def by (rule commutant_of_rotated_projections[OF WW v00])
  have sub: "?C (Suc k) \<subseteq> ?C k" for k using C by auto
  have strict: "?C (Suc k) \<noteq> ?C k" if k: "k < 2 * D" for k
  proof (cases "k < D")
    case True
    let ?X = "outer (axis (h k) 1) (axis (h D) 1) :: complex ^ 'd ^ 'd"
    have "?X ** outer (v i) (v i) = outer (v i) (v i) ** ?X" if "i < k" for i
      unfolding outer_axis_commutes using that True by (simp add: v1)
    hence "?X \<in> ?C k" using C by blast
    moreover have "\<not> ?X ** outer (v k) (v k) = outer (v k) (v k) ** ?X"
    proof
      assume "?X ** outer (v k) (v k) = outer (v k) (v k) ** ?X"
      hence "(if h k = h k then v k $ h D * cnj (v k $ h D) else 0) = (if h D = h D then v k $ h k * cnj (v k $ h k) else 0)"
        unfolding outer_axis_commutes by blast
      thus False using True by (simp add: v1)
    qed
    hence "?X \<notin> ?C (Suc k)" using C by blast
    ultimately show ?thesis by blast
  next
    case False
    define j where "j = k - D"
    have j: "k = D + j" "j < D" using False k by (simp_all add: j_def)
    let ?X = "outer (axis (h j) 1) (axis (h j) 1) :: complex ^ 'd ^ 'd"
    have "?X ** outer (v i) (v i) = outer (v i) (v i) ** ?X" if i: "i < k" for i
    proof (cases "i < D")
      case True
      have "v i $ p = (if p = h i then 1 else 0)" for p using hs[of p] v1[OF True] hi[of _ i] True by auto
      thus ?thesis unfolding outer_axis_commutes using hi[of i j] True j by auto
    next
      case False
      have "v (D + (i - D)) $ h j = (if j = i - D then 3/5 else 0)" using i False j by (intro v2) simp_all
      hence "v i $ h j = 0" using i False j by auto
      thus ?thesis unfolding outer_axis_commutes by simp
    qed
    hence "?X \<in> ?C k" using C by blast
    moreover have "\<not> ?X ** outer (v k) (v k) = outer (v k) (v k) ** ?X"
    proof
      assume a: "?X ** outer (v k) (v k) = outer (v k) (v k) ** ?X"
      obtain m where m: "m \<le> D" "m < j \<or> m = D" "v (D + j) $ h m \<noteq> 0" using v3[OF j(2)] by blast
      have "h m \<noteq> h j" using hi[of m j] m j by auto
      hence "v k $ h j * cnj (v k $ h m) = 0" using a[unfolded outer_axis_commutes, rule_format, of "h j" "h m"] by simp
      moreover have "v k $ h j = 3/5" unfolding j(1) using v2[of j j] j(2) by simp
      ultimately show False using m(3) j(1) by simp
    qed
    hence "?X \<notin> ?C (Suc k)" using C by blast
    ultimately show ?thesis by blast
  qed
  have last: "?C (2 * D) = mspace.span {mat 1}"
  proof
    show "mspace.span {mat 1} \<subseteq> ?C (2 * D)" by (auto simp: commutant_def mspace.span_singleton mult_mscale)
    show "?C (2 * D) \<subseteq> mspace.span {mat 1}"
    proof
      fix X assume "X \<in> ?C (2 * D)"
      hence X: "X ** outer (v i) (v i) = outer (v i) (v i) ** X" if "i < 2 * D" for i using C that by blast
      have off: "X $ h i $ h j = 0" if ij: "i \<le> D" "j \<le> D" "i \<noteq> j" for i j
      proof -
        have *: "X $ h p $ h i = 0 \<and> X $ h i $ h p = 0" if i: "i < D" and p: "p \<le> D" "p \<noteq> i" for i p
        proof -
          have vi: "v i $ a = (if a = h i then 1 else 0)" for a using hs[of a] v1[OF i] hi[of _ i] i by auto
          have hp: "h p \<noteq> h i" using hi[of p i] i p by simp
          have l: "(X ** outer (v i) (v i)) $ a $ b = (if b = h i then X $ a $ h i else 0)" "(outer (v i) (v i) ** X) $ a $ b = (if a = h i then X $ h i $ b else 0)" for a b
            by (simp_all add: matrix_matrix_mult_def outer_def vi if_distrib[of cnj] if_distrib[of "\<lambda>x. _ * x"] if_distrib[of "\<lambda>x. x * _"] cong: if_cong)
          have "(X ** outer (v i) (v i)) $ a $ b = (outer (v i) (v i) ** X) $ a $ b" for a b using X[of i] i by simp
          from this[of "h p" "h i"] this[of "h i" "h p"] show ?thesis unfolding l using hp by simp
        qed
        show ?thesis using *[of i j] *[of j i] ij by (cases "i < D") auto
      qed
      have diag: "X $ a $ b = 0" if "a \<noteq> b" for a b using hs[of a] hs[of b] off that by auto
      have eq: "X $ h j $ h j = X $ h D $ h D" if "j < D" for j using that
      proof (induction j rule: less_induct)
        case (less j)
        obtain m where m: "m \<le> D" "m < j \<or> m = D" "v (D + j) $ h m \<noteq> 0" using v3[OF less(2)] by blast
        have vj: "v (D + j) $ h j = (if j = j then 3/5 else 0)" using less(2) by (intro v2) simp_all
        have "v (D + j) $ h j \<noteq> 0" unfolding vj by simp
        hence "X $ h j $ h j = X $ h m $ h m" using X[of "D + j"] less(2) m(3) by (intro commutes_with_outer_diagonal[OF _ diag]) simp_all
        thus ?case using m(2) less by auto
      qed
      have entry: "X $ a $ b = mscale (X $ h D $ h D) (mat 1) $ a $ b" for a b
      proof (cases "a = b")
        case True
        obtain j where j: "j \<le> D" "b = h j" using hs by blast
        have "X $ b $ b = X $ h D $ h D" using eq[of j] j by (cases "j = D") simp_all
        thus ?thesis using True by (simp add: mat_def)
      next
        case False thus ?thesis using diag by (simp add: mat_def)
      qed
      have "X = mscale (X $ h D $ h D) (mat 1)" unfolding vec_eq_iff by (intro allI) (rule entry)
      thus "X \<in> mspace.span {mat 1}" unfolding mspace.span_singleton by (rule range_eqI)
    qed
  qed
  have e: "adj (outer (axis (h 0) 1) (axis (h 0) 1) :: complex ^ 'd ^ 'd) = outer (axis (h 0) 1) (axis (h 0) 1)"
    "outer (axis (h 0) 1) (axis (h 0) 1) ** outer (axis (h 0) 1) (axis (h 0) 1) = (outer (axis (h 0) 1) (axis (h 0) 1) :: complex ^ 'd ^ 'd)"
    using v00 by (simp_all add: adj_outer outer_mult_outer vec_eq_iff)
  have 2: "2 * CARD('d) - 2 = 2 * D" using D(2) by simp
  show ?thesis unfolding 2
    using cut_then_rotate_channel[OF WW e] strict sub last by (intro exI[of _ W] exI[of _ "outer (axis (h 0) 1) (axis (h 0) 1)"]) blast
qed

definition multiplicative_index :: "('k::finite \<Rightarrow> complex ^ 'd::finite ^ 'd) \<Rightarrow> nat" where
  "multiplicative_index A = (LEAST k. \<forall>j\<ge>k. commutant (power_system A j) = commutant (power_system A k))"

theorem index_example:
  assumes d: "2 \<le> CARD('d::finite)"
  shows "\<exists>A :: bool \<Rightarrow> complex ^ 'd ^ 'd. channel A \<and> unital A \<and> multiplicative_index A = 2 * CARD('d) - 2 \<and>
    (\<forall>k<2 * CARD('d) - 2. generated_algebra (power_system A k) \<subset> generated_algebra (power_system A (Suc k))) \<and>
    generated_algebra (power_system A (2 * CARD('d) - 2)) = UNIV"
proof -
  obtain W e :: "complex ^ 'd ^ 'd" where We: "channel (cut_then_rotate W e)" "unital (cut_then_rotate W e)"
    "\<And>k. k < 2 * CARD('d) - 2 \<Longrightarrow> commutant (power_system (cut_then_rotate W e) (Suc k)) \<subset> commutant (power_system (cut_then_rotate W e) k)"
    "commutant (power_system (cut_then_rotate W e) (2 * CARD('d) - 2)) = mspace.span {mat 1}"
    using cyclic_example[OF d] by blast
  define A where "A = cut_then_rotate W e"
  note A = We[folded A_def]
  let ?n = "2 * CARD('d) - 2"
  have sc: "star_closed (power_system A k)" for k using power_system_adj by (auto simp: star_closed_def)
  have g: "generated_algebra (power_system A k) = commutant (commutant (power_system A k))" for k by (rule generated_algebra_eq[OF sc])
  have anti: "commutant T \<subseteq> commutant S" if "S \<subseteq> T" for S T :: "(complex ^ 'd ^ 'd) set" using that by (auto simp: commutant_def)
  have triple: "commutant (commutant (commutant S)) = commutant S" for S :: "(complex ^ 'd ^ 'd) set" by (auto simp: commutant_def)
  have top: "commutant (power_system A j) = mspace.span {mat 1}" if "?n \<le> j" for j
  proof
    show "commutant (power_system A j) \<subseteq> mspace.span {mat 1}" using anti[OF power_system_mono[OF A(1) that]] A(4) by simp
    show "mspace.span {mat 1} \<subseteq> commutant (power_system A j)" by (auto simp: commutant_def mspace.span_singleton mult_mscale)
  qed
  have "multiplicative_index A = ?n" unfolding multiplicative_index_def
  proof (rule Least_equality)
    show "\<forall>j\<ge>?n. commutant (power_system A j) = commutant (power_system A ?n)" using top by simp
    fix k assume k: "\<forall>j\<ge>k. commutant (power_system A j) = commutant (power_system A k)"
    show "?n \<le> k"
    proof (rule ccontr)
      assume "\<not> ?n \<le> k"
      hence "commutant (power_system A (Suc k)) \<subset> commutant (power_system A k)" by (intro A(3)) simp
      thus False using k[rule_format, of "Suc k"] by simp
    qed
  qed
  moreover have "generated_algebra (power_system A k) \<subset> generated_algebra (power_system A (Suc k))" if "k < ?n" for k
  proof -
    have "commutant (commutant (power_system A k)) \<noteq> commutant (commutant (power_system A (Suc k)))"
    proof
      assume "commutant (commutant (power_system A k)) = commutant (commutant (power_system A (Suc k)))"
      hence "commutant (power_system A k) = commutant (power_system A (Suc k))" using triple by metis
      thus False using A(3)[OF that] by simp
    qed
    thus ?thesis unfolding g using anti[of "commutant (power_system A (Suc k))" "commutant (power_system A k)"] A(3)[OF that] by blast
  qed
  moreover have "generated_algebra (power_system A ?n) = UNIV" unfolding g A(4) by (auto simp: commutant_def mspace.span_singleton mult_mscale)
  ultimately show ?thesis using A(1,2) by blast
qed

end

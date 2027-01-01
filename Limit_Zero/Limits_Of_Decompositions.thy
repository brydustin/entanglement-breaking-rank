theory Limits_Of_Decompositions
  imports Large_Overlaps
begin

section \<open>Limits of decompositions at $t\to0$\<close>

text \<open>Unit vectors $x_k,y_k$ and weights $w_k\ge0$ with $\sum_kw_k\,x_kx_k^*\otimes y_ky_k^*=I+tF$.\<close>

definition weighted_decomposition :: "real \<Rightarrow> ('d \<times> 'd \<Rightarrow> complex ^ 'd::finite) \<Rightarrow> ('d \<times> 'd \<Rightarrow> complex ^ 'd) \<Rightarrow> ('d \<times> 'd \<Rightarrow> real) \<Rightarrow> bool" where
  "weighted_decomposition t x y w \<longleftrightarrow> (\<forall>k. cinner (x k) (x k) = 1 \<and> cinner (y k) (y k) = 1 \<and> 0 \<le> w k) \<and>
     square_decomposition t (\<lambda>k. of_real (sqrt (w k)) *s x k) y"

definition decomposition_limit :: "(nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> 'd \<times> 'd \<Rightarrow> complex ^ 'd::finite) \<Rightarrow> (nat \<Rightarrow> 'd \<times> 'd \<Rightarrow> complex ^ 'd) \<Rightarrow>
    ('d \<times> 'd \<Rightarrow> complex ^ 'd) \<Rightarrow> ('d \<times> 'd \<Rightarrow> complex ^ 'd) \<Rightarrow> bool" where
  "decomposition_limit t x y X Y \<longleftrightarrow> (\<forall>n. t n \<noteq> 0 \<and> (\<exists>w. weighted_decomposition (t n) (x n) (y n) w)) \<and> t \<longlonglongrightarrow> 0 \<and>
     (\<forall>k. (\<lambda>n. x n k) \<longlonglongrightarrow> X k) \<and> (\<forall>k. (\<lambda>n. y n k) \<longlonglongrightarrow> Y k)"

lemma weighted_normal_form:
  fixes x y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite"
  assumes W: "weighted_decomposition t x y w" and t0: "t \<noteq> 0" and t1: "t < 1" and tl: "- 1 \<le> t * real CARD('d)" and d: "CARD('d) \<ge> 2"
  shows "w k = (real CARD('d) + t) / real CARD('d)"
    and "\<exists>c. (\<forall>k. cmod (c k) = 1) \<and> normal_decomposition t (\<lambda>k. c k *s x k) y"
proof -
  let ?d = "real CARD('d)" and ?W = "(real CARD('d) + t) / real CARD('d)"
  have u: "cinner (x k) (x k) = 1" "cinner (y k) (y k) = 1" "0 \<le> w k" for k using W unfolding weighted_decomposition_def by blast+
  have dec: "square_decomposition t (\<lambda>k. of_real (sqrt (w k)) *s x k) y" using W unfolding weighted_decomposition_def by blast
  have rr: "complex_of_real (sqrt (w k)) * of_real (sqrt (w k)) = of_real (w k)" for k
    unfolding of_real_mult[symmetric] real_sqrt_mult_self abs_of_nonneg[OF u(3)] ..
  have w: "w k = ?W" for k
  proof -
    have "complex_of_real (norm_sq (of_real (sqrt (w k)) *s x k) * norm_sq (y k)) = of_real (w k)"
      unfolding of_real_mult cinner_self[symmetric] cinner_scale_left cinner_scale_right u by (simp add: rr)
    thus ?thesis unfolding raw_norms(1)[OF dec t0 t1 tl d] of_real_eq_iff by simp
  qed
  thus "w k = ?W" .
  have "0 \<le> ?W" using u(3) w by metis
  have d0: "0 < ?d" by simp
  have "?W \<noteq> 0"
  proof
    assume "?W = 0"
    hence "t * ?d = - (?d * ?d)" using d0 by (simp add: add_eq_0_iff)
    moreover have "2 * 2 \<le> ?d * ?d" by (rule mult_mono) (use d in simp_all)
    ultimately show False using tl by linarith
  qed
  hence W0: "0 < ?W" using \<open>0 \<le> ?W\<close> by linarith
  hence dt: "0 < ?d + t" using d0 by (simp add: zero_less_divide_iff)
  let ?s = "complex_of_real (sqrt ?W)"
  have s0: "?s \<noteq> 0" unfolding of_real_eq_0_iff real_sqrt_eq_0_iff using W0 by linarith
  have Wc: "complex_of_real ?W \<noteq> 0" unfolding of_real_eq_0_iff using W0 by linarith
  have ss: "?s * ?s = of_real ?W" using rr unfolding w .
  obtain \<theta> where \<theta>: "\<And>k. cmod (\<theta> k) = 1"
    and yx: "\<And>k. cinner (y k) (of_real (sqrt (w k)) *s x k) = of_real (sqrt ((1 + t * ?d) / ?d)) * \<theta> k"
    and off: "\<And>j k. j \<noteq> k \<Longrightarrow> cinner (of_real (sqrt (w j)) *s x j) (of_real (sqrt (w k)) *s x k) * cinner (y k) (y j) = of_real (t / ?d) * (cnj (\<theta> j) * \<theta> k)"
    using decomposition_phases[OF dec t0 t1 tl d] by blast
  have u2: "\<theta> k * cnj (\<theta> k) = 1" for k using \<theta>[of k] by (simp only: complex_norm_square[symmetric]) simp
  have 3: "cinner (y k) (cnj (\<theta> k) *s x k) = of_real (nu ?d t)" for k
  proof -
    have q: "sqrt ((1 + t * ?d) / ?d) = sqrt ?W * nu ?d t" unfolding nu_def real_sqrt_mult[symmetric] using dt by simp
    have "?s * cinner (y k) (x k) = ?s * (of_real (nu ?d t) * \<theta> k)" using yx[of k] unfolding w cinner_scale_right q by (simp add: mult_ac)
    hence "cinner (y k) (x k) = of_real (nu ?d t) * \<theta> k" using s0 by (rule mult_left_cancel[THEN iffD1, rotated])
    thus ?thesis unfolding cinner_scale_right using u2[of k] by (simp add: mult_ac)
  qed
  have 4: "cinner (cnj (\<theta> j) *s x j) (cnj (\<theta> k) *s x k) * cinner (y k) (y j) = of_real (tau ?d t)" if "j \<noteq> k" for j k
  proof -
    have "of_real ?W * (cinner (x j) (x k) * cinner (y k) (y j)) = of_real (t / ?d) * (cnj (\<theta> j) * \<theta> k)"
      using off[OF that] unfolding w cinner_scale_left cinner_scale_right ss[symmetric] by (simp add: mult_ac)
    also have "\<dots> = of_real ?W * (of_real (tau ?d t) * (cnj (\<theta> j) * \<theta> k))"
    proof -
      have "t / ?d = ?W * tau ?d t" using dt by (simp add: tau_def)
      thus ?thesis by (simp only: of_real_mult mult.assoc)
    qed
    finally have "cinner (x j) (x k) * cinner (y k) (y j) = of_real (tau ?d t) * (cnj (\<theta> j) * \<theta> k)"
      by (rule mult_left_cancel[THEN iffD1, rotated]) (rule Wc)
    hence "cinner (cnj (\<theta> j) *s x j) (cnj (\<theta> k) *s x k) * cinner (y k) (y j) = of_real (tau ?d t) * ((\<theta> j * cnj (\<theta> j)) * (\<theta> k * cnj (\<theta> k)))"
      unfolding cinner_scale_left cinner_scale_right by (simp add: mult_ac)
    thus ?thesis unfolding u2 by simp
  qed
  have 5: "of_real (?d + t) * (\<Sum>m\<in>UNIV. (cnj (\<theta> m) *s x m) $ i * cnj ((cnj (\<theta> m) *s x m) $ k) * (y m $ j * cnj (y m $ l)))
        = of_real ?d * ((if i = k \<and> j = l then 1 else 0) + of_real t * (if i = l \<and> j = k then 1 else 0))" for i j k l
  proof -
    have "(of_real (sqrt (w m)) *s x m) $ i * cnj ((of_real (sqrt (w m)) *s x m) $ k) * (y m $ j * cnj (y m $ l))
        = of_real ?W * ((cnj (\<theta> m) *s x m) $ i * cnj ((cnj (\<theta> m) *s x m) $ k) * (y m $ j * cnj (y m $ l)))" for m
    proof -
      have "(cnj (\<theta> m) *s x m) $ i * cnj ((cnj (\<theta> m) *s x m) $ k) * (y m $ j * cnj (y m $ l)) = (\<theta> m * cnj (\<theta> m)) * (x m $ i * cnj (x m $ k) * (y m $ j * cnj (y m $ l)))" by simp
      moreover have "(of_real (sqrt (w m)) *s x m) $ i * cnj ((of_real (sqrt (w m)) *s x m) $ k) * (y m $ j * cnj (y m $ l)) = (?s * ?s) * (x m $ i * cnj (x m $ k) * (y m $ j * cnj (y m $ l)))"
        unfolding w by (simp only: vector_smult_component complex_cnj_mult complex_cnj_complex_of_real mult_ac)
      ultimately show ?thesis unfolding u2 ss by simp
    qed
    hence e: "of_real ?W * (\<Sum>m\<in>UNIV. (cnj (\<theta> m) *s x m) $ i * cnj ((cnj (\<theta> m) *s x m) $ k) * (y m $ j * cnj (y m $ l)))
        = (if i = k \<and> j = l then 1 else 0) + of_real t * (if i = l \<and> j = k then 1 else 0)"
      using square_decompositionD[OF dec, of i k j l] by (simp only: sum_distrib_left)
    have "complex_of_real (?d + t) = of_real ?d * of_real ?W" unfolding of_real_mult[symmetric] using d0 by simp
    thus ?thesis unfolding e[symmetric] by (simp only: mult.assoc)
  qed
  have "normal_decomposition t (\<lambda>k. cnj (\<theta> k) *s x k) y"
    unfolding normal_decomposition_def using 3 4 5 u u2 by (simp add: cinner_scale_left cinner_scale_right mult.commute)
  thus "\<exists>c. (\<forall>k. cmod (c k) = 1) \<and> normal_decomposition t (\<lambda>k. c k *s x k) y"
    using \<theta> by (intro exI[of _ "\<lambda>k. cnj (\<theta> k)"]) simp
qed

lemma decomposition_limit_normal:
  fixes X Y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite"
  assumes L: "decomposition_limit t x y X Y" and d: "2 \<le> CARD('d)"
  shows "\<exists>r c C. strict_mono r \<and> (\<forall>n k. cmod (c n k) = 1) \<and> (\<forall>k. cmod (C k) = 1) \<and>
    zero_limit (\<lambda>n. t (r n)) (\<lambda>n k. c n k *s x (r n) k) (\<lambda>n. y (r n)) (\<lambda>k. C k *s X k) Y"
proof -
  let ?d = "real CARD('d)"
  have t: "t \<longlonglongrightarrow> 0" and t0: "\<And>n. t n \<noteq> 0" and W: "\<And>n. \<exists>w. weighted_decomposition (t n) (x n) (y n) w"
    and lim: "\<And>k. (\<lambda>n. x n k) \<longlonglongrightarrow> X k" "\<And>k. (\<lambda>n. y n k) \<longlonglongrightarrow> Y k" using L unfolding decomposition_limit_def by blast+
  have "eventually (\<lambda>n. t n < 1) sequentially" by (rule order_tendstoD(2)[OF t]) simp
  moreover have "eventually (\<lambda>n. - 1 < t n * ?d) sequentially"
    by (rule order_tendstoD(1)[OF tendsto_mult_left_zero[OF t]]) simp
  ultimately have "eventually (\<lambda>n. t n < 1 \<and> - 1 < t n * ?d) sequentially" by (rule eventually_conj)
  then obtain M where M: "\<And>n. M \<le> n \<Longrightarrow> t n < 1 \<and> - 1 < t n * ?d" unfolding eventually_sequentially by blast
  have "\<exists>c. (\<forall>k. cmod (c k) = 1) \<and> normal_decomposition (t (n + M)) (\<lambda>k. c k *s x (n + M) k) (y (n + M))" for n
  proof -
    obtain w where w: "weighted_decomposition (t (n + M)) (x (n + M)) (y (n + M)) w" using W by blast
    have "t (n + M) < 1" "- 1 \<le> t (n + M) * ?d" using M[of "n + M"] by simp_all
    thus ?thesis using weighted_normal_form(2)[OF w t0] d by blast
  qed
  then obtain c where c: "\<And>n k. cmod (c n k) = 1" and N: "\<And>n. normal_decomposition (t (n + M)) (\<lambda>k. c n k *s x (n + M) k) (y (n + M))" by metis
  have cb: "norm (c n k) \<le> 1" for n k by (simp add: c)
  obtain s C C' where s: "strict_mono s" and C: "\<And>k. (\<lambda>n. c (s n) k) \<longlonglongrightarrow> C k" and "\<And>k. (\<lambda>n. c (s n) k) \<longlonglongrightarrow> C' k"
    using convergent_subsequences[of c 1 c, OF cb cb] by blast
  have C1: "cmod (C k) = 1" for k by (rule LIMSEQ_unique[OF tendsto_norm[OF C]]) (simp add: c)
  define r where "r n = s n + M" for n
  have r: "strict_mono r" using s unfolding r_def strict_mono_def by simp
  have "zero_limit (\<lambda>n. t (r n)) (\<lambda>n k. c (s n) k *s x (r n) k) (\<lambda>n. y (r n)) (\<lambda>k. C k *s X k) Y"
    unfolding zero_limit_def
  proof (intro conjI allI)
    fix n k
    show "normal_decomposition (t (r n)) (\<lambda>k. c (s n) k *s x (r n) k) (y (r n))" unfolding r_def by (rule N)
    show "t (r n) \<noteq> 0" by (rule t0)
    show "t (r n) < 1" "- 1 \<le> t (r n) * ?d" using M[of "r n"] by (simp_all add: r_def)
    show "(\<lambda>n. t (r n)) \<longlonglongrightarrow> 0" by (rule subsequence_limit[OF t r])
    show "(\<lambda>n. c (s n) k *s x (r n) k) \<longlonglongrightarrow> C k *s X k" by (rule tendsto_scale_vector[OF C subsequence_limit[OF lim(1) r]])
    show "(\<lambda>n. y (r n) k) \<longlonglongrightarrow> Y k" by (rule subsequence_limit[OF lim(2) r])
  qed
  hence "strict_mono r \<and> (\<forall>n k. cmod (c (s n) k) = 1) \<and> (\<forall>k. cmod (C k) = 1) \<and>
    zero_limit (\<lambda>n. t (r n)) (\<lambda>n k. c (s n) k *s x (r n) k) (\<lambda>n. y (r n)) (\<lambda>k. C k *s X k) Y" by (simp only: r c C1 simp_thms)
  thus ?thesis by (intro exI[of _ r] exI[of _ "\<lambda>n. c (s n)"] exI[of _ C])
qed

lemma decomposition_limit_swap: "decomposition_limit t x y X Y \<Longrightarrow> decomposition_limit t y x Y X"
proof -
  have "weighted_decomposition s v u w" if W: "weighted_decomposition s u v w" for s w and u v :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite"
  proof -
    have S: "square_decomposition s (\<lambda>k. of_real (sqrt (w k)) *s u k) v" and u: "\<forall>k. cinner (u k) (u k) = 1 \<and> cinner (v k) (v k) = 1 \<and> 0 \<le> w k"
      using W unfolding weighted_decomposition_def by blast+
    have "square_decomposition s (\<lambda>k. of_real (sqrt (w k)) *s v k) u" unfolding square_decomposition_def
    proof (intro allI)
      fix i j k l
      have "(\<Sum>m\<in>UNIV. (of_real (sqrt (w m)) *s v m) $ i * cnj ((of_real (sqrt (w m)) *s v m) $ k) * (u m $ j * cnj (u m $ l)))
          = (\<Sum>m\<in>UNIV. (of_real (sqrt (w m)) *s u m) $ j * cnj ((of_real (sqrt (w m)) *s u m) $ l) * (v m $ i * cnj (v m $ k)))"
        by (intro sum.cong refl) (simp add: mult_ac)
      also have "\<dots> = (if j = l \<and> i = k then 1 else 0) + of_real s * (if j = k \<and> i = l then 1 else 0)" by (rule square_decompositionD[OF S])
      finally show "(\<Sum>m\<in>UNIV. (of_real (sqrt (w m)) *s v m) $ i * cnj ((of_real (sqrt (w m)) *s v m) $ k) * (u m $ j * cnj (u m $ l)))
          = (if i = k \<and> j = l then 1 else 0) + of_real s * (if i = l \<and> j = k then 1 else 0)" by (simp add: conj_commute)
    qed
    thus ?thesis unfolding weighted_decomposition_def using u by blast
  qed
  thus "decomposition_limit t x y X Y \<Longrightarrow> decomposition_limit t y x Y X" unfolding decomposition_limit_def by blast
qed

text \<open>The moduli and the phases in the limit.\<close>

theorem decomposition_limit_relations:
  fixes X Y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite"
  assumes L: "decomposition_limit t x y X Y" and d: "2 \<le> CARD('d)"
  shows "cinner (X k) (X k) = 1" "cinner (Y k) (Y k) = 1" "(cmod (cinner (X j) (Y k)))\<^sup>2 = 1 / CARD('d)"
    "j \<noteq> k \<Longrightarrow> cinner (X j) (X k) * cinner (Y j) (Y k) = 0"
proof -
  obtain r c C where C: "\<And>k. cmod (C k) = 1" and Z: "zero_limit (\<lambda>n. t (r n)) (\<lambda>n k. c n k *s x (r n) k) (\<lambda>n. y (r n)) (\<lambda>k. C k *s X k) Y"
    using decomposition_limit_normal[OF L d] by blast
  note R = zero_limit_relations[OF Z d]
  have CC: "cnj (C k) * C k = 1" for k using complex_norm_square[of "C k"] C[of k] by (simp add: mult.commute)
  have C0: "C k \<noteq> 0" for k using C[of k] by auto
  have "(cnj (C k) * C k) * cinner (X k) (X k) = 1" using R(1)[of k] by (simp add: cinner_scale_left cinner_scale_right mult_ac)
  thus "cinner (X k) (X k) = 1" unfolding CC by simp
  show "cinner (Y k) (Y k) = 1" by (rule R(2))
  show "(cmod (cinner (X j) (Y k)))\<^sup>2 = 1 / CARD('d)" using R(5)[of j k] by (simp add: cinner_scale_left norm_mult C)
  assume "j \<noteq> k"
  hence "cinner (X j) (X k) * cinner (Y k) (Y j) = 0" using R(4)[of j k] C0 by (simp add: cinner_scale_left cinner_scale_right)
  thus "cinner (X j) (X k) * cinner (Y j) (Y k) = 0" unfolding cinner_commute[of "Y k" "Y j"] by simp
qed

theorem limit_phases:
  fixes X Y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite"
  assumes Z: "zero_limit t x y X Y" and d: "2 \<le> CARD('d)" and jk: "j \<noteq> k"
  defines "h \<equiv> of_nat CARD('d) * cinner (X j) (Y k) * cinner (Y j) (X k)"
  shows "cmod h = 1" "(cinner (X j) (X k))\<^sup>2 = of_real ((cmod (cinner (X j) (X k)))\<^sup>2) * h"
    "(cinner (Y j) (Y k))\<^sup>2 = of_real ((cmod (cinner (Y j) (Y k)))\<^sup>2) * h"
proof -
  note D = zero_limitD[OF Z] and R = zero_limit_relations[OF Z d]
  let ?d = "real CARD('d)"
  have "(cmod h)\<^sup>2 = ?d\<^sup>2 * (cmod (cinner (X j) (Y k)))\<^sup>2 * (cmod (cinner (X k) (Y j)))\<^sup>2"
    unfolding h_def norm_mult power_mult_distrib cmod_cinner_commute[of "Y j" "X k"] by simp
  hence "(cmod h)\<^sup>2 = 1" unfolding R(5) by (simp add: power2_eq_square)
  thus "cmod h = 1" using norm_ge_zero[of h] by (auto simp: power2_eq_1_iff)
  have dt: "0 < ?d + t n" "(t n)\<^sup>2 \<noteq> 1" for n
  proof -
    have "- 1 < t n"
    proof (rule ccontr)
      assume "\<not> - 1 < t n"
      hence "t n * ?d \<le> (- 1) * ?d" by (intro mult_right_mono) auto
      thus False using D(4)[of n] d by simp
    qed
    thus "0 < ?d + t n" "(t n)\<^sup>2 \<noteq> 1" using D(3)[of n] d by (auto simp: power2_eq_1_iff)
  qed
  define H where "H n = cinner (x n j) (y n k) * cinner (y n j) (x n k)" for n
  have H: "cmod (H n) = 1 / (?d + t n)" for n
  proof -
    have "(cmod (H n))\<^sup>2 = (1 / (?d + t n))\<^sup>2"
      unfolding H_def norm_mult power_mult_distrib normal_relations(2,3)[OF D(1,2) dt(2,1) jk] by (simp add: power2_eq_square)
    thus ?thesis using dt(1)[of n] by (simp add: power2_eq_iff_nonneg)
  qed
  have Hl: "(\<lambda>n. of_real (?d + t n) * H n) \<longlonglongrightarrow> h"
  proof -
    have "(\<lambda>n. of_real (?d + t n) * H n) \<longlonglongrightarrow> of_real (?d + 0) * (cinner (X j) (Y k) * cinner (Y j) (X k))"
      unfolding H_def by (intro tendsto_mult tendsto_of_real tendsto_add tendsto_const tendsto_cinner D(5-7))
    thus ?thesis by (simp add: h_def mult.assoc)
  qed
  have phase: "z\<^sup>2 = of_real ((cmod z)\<^sup>2) * (of_real (?d + t n) * H n)" if "\<exists>r > 0. z\<^sup>2 = of_real r * H n" for z n
  proof -
    from that obtain r where r: "r > 0" "z\<^sup>2 = of_real r * H n" by (elim exE conjE)
    have "cmod (z\<^sup>2) = r * (1 / (?d + t n))" unfolding r(2) norm_mult H using r(1) by simp
    hence "r = (cmod z)\<^sup>2 * (?d + t n)" using dt(1)[of n] by (simp add: norm_power field_simps)
    thus ?thesis unfolding r(2) by (simp only: of_real_mult mult.assoc)
  qed
  note E = equiangular_tight_frame(4,5)[OF D(1,2,3,4) d jk]
  show "(cinner (X j) (X k))\<^sup>2 = of_real ((cmod (cinner (X j) (X k)))\<^sup>2) * h"
  proof (rule LIMSEQ_unique)
    show "(\<lambda>n. (cinner (x n j) (x n k))\<^sup>2) \<longlonglongrightarrow> (cinner (X j) (X k))\<^sup>2" by (intro tendsto_power tendsto_cinner D(6))
    show "(\<lambda>n. (cinner (x n j) (x n k))\<^sup>2) \<longlonglongrightarrow> of_real ((cmod (cinner (X j) (X k)))\<^sup>2) * h"
      unfolding phase[OF E(1)[folded H_def]] by (intro tendsto_mult Hl tendsto_of_real tendsto_power tendsto_norm tendsto_cinner D(6))
  qed
  show "(cinner (Y j) (Y k))\<^sup>2 = of_real ((cmod (cinner (Y j) (Y k)))\<^sup>2) * h"
  proof (rule LIMSEQ_unique)
    show "(\<lambda>n. (cinner (y n j) (y n k))\<^sup>2) \<longlonglongrightarrow> (cinner (Y j) (Y k))\<^sup>2" by (intro tendsto_power tendsto_cinner D(7))
    show "(\<lambda>n. (cinner (y n j) (y n k))\<^sup>2) \<longlonglongrightarrow> of_real ((cmod (cinner (Y j) (Y k)))\<^sup>2) * h"
      unfolding phase[OF E(2)[folded H_def]] by (intro tendsto_mult Hl tendsto_of_real tendsto_power tendsto_norm tendsto_cinner D(7))
  qed
qed

section \<open>The excluded limits\<close>

text \<open>The four cases of the theorem for $d\ge4$.  By @{thm [source] decomposition_limit_swap} they also hold with $x$ and $y$ exchanged.\<close>

theorem excluded_limits:
  fixes X Y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite" and e f :: "'d \<Rightarrow> complex ^ 'd"
  assumes L: "decomposition_limit t x y X Y" and d: "4 \<le> CARD('d)"
  shows "(\<And>i p. cinner (e i) (e p) = (if i = p then 1 else 0)) \<Longrightarrow> (\<And>k. X k = c k *s e (a k)) \<Longrightarrow>
      (i0, p0) \<in> {(i, p). i \<noteq> p \<and> linked (fibre a) Y i p}\<^sup>*"
    and "(\<And>i p. cinner (e i) (e p) = (if i = p then 1 else 0)) \<Longrightarrow> (\<And>j l. cinner (f j) (f l) = (if j = l then 1 else 0)) \<Longrightarrow>
      (\<And>k. \<exists>i c. X k = c *s e i) \<Longrightarrow> \<not> (\<forall>k. \<exists>j c. Y k = c *s f j)"
    and "(\<And>i p. cinner (e i) (e p) = (if i = p then 1 else 0)) \<Longrightarrow> (\<And>k. \<exists>i c. X k = c *s e i) \<Longrightarrow> strict_mono s \<Longrightarrow>
      \<not> (\<forall>j l. cinner (X j) (X l) = 0 \<longrightarrow> (\<lambda>n. (cmod (cinner (x (s n) j) (x (s n) l)))\<^sup>2 / t (s n)) \<longlonglongrightarrow> 0)"
    and "cinner u u = 1 \<Longrightarrow> cinner v v = 1 \<Longrightarrow> cinner u v = 0 \<Longrightarrow>
      (\<And>k. (\<exists>c. X k = c *s u) \<or> (\<exists>c. X k = c *s v) \<or> cinner u (X k) = 0 \<and> cinner v (X k) = 0) \<Longrightarrow>
      \<exists>j k. cinner (X j) (X k) = 0 \<and> cinner (Y j) (Y k) = 0"
proof -
  have d2: "2 \<le> CARD('d)" using d by simp
  obtain r b C where C: "\<And>k. cmod (C k) = 1" and Z: "zero_limit (\<lambda>n. t (r n)) (\<lambda>n k. b n k *s x (r n) k) (\<lambda>n. y (r n)) (\<lambda>k. C k *s X k) Y"
    using decomposition_limit_normal[OF L d2] by blast
  have C0: "C k \<noteq> 0" for k using C[of k] by auto
  have mult: "\<exists>c. C k *s X k = c *s w" if "\<exists>c. X k = c *s w" for k and w using that by (metis vec.scale_scale)
  have multi: "\<exists>i c. C k *s X k = c *s e i" if "\<exists>i c. X k = c *s e i" for k and e :: "'d \<Rightarrow> complex ^ 'd" using that mult by blast
  {
    fix e :: "'d \<Rightarrow> complex ^ 'd" and c a i0 p0
    assume e: "\<And>i p. cinner (e i) (e p) = (if i = p then 1 else 0)" and X: "\<And>k. X k = c k *s e (a k)"
    have X': "C k *s X k = (C k * c k) *s e (a k)" for k unfolding X vec.scale_scale ..
    show "(i0, p0) \<in> {(i, p). i \<noteq> p \<and> linked (fibre a) Y i p}\<^sup>*" by (rule ccontr) (rule limit_not_disconnected[OF Z d e X'])
  next
    fix e f :: "'d \<Rightarrow> complex ^ 'd"
    assume "\<And>i p. cinner (e i) (e p) = (if i = p then 1 else 0)" "\<And>j l. cinner (f j) (f l) = (if j = l then 1 else 0)" "\<And>k. \<exists>i c. X k = c *s e i"
    thus "\<not> (\<forall>k. \<exists>j c. Y k = c *s f j)" using limit_not_in_two_bases[OF Z d _ _ multi] by blast
  next
    fix u v :: "complex ^ 'd"
    assume e: "cinner u u = 1" "cinner v v = 1" "cinner u v = 0"
      and X: "\<And>k. (\<exists>c. X k = c *s u) \<or> (\<exists>c. X k = c *s v) \<or> cinner u (X k) = 0 \<and> cinner v (X k) = 0"
    show "\<exists>j k. cinner (X j) (X k) = 0 \<and> cinner (Y j) (Y k) = 0"
    proof (rule ccontr)
      assume n: "\<not> ?thesis"
      show False
      proof (rule limit_without_isolated_pair[OF Z d e])
        show "(\<exists>c. C k *s X k = c *s u) \<or> (\<exists>c. C k *s X k = c *s v) \<or> cinner u (C k *s X k) = 0 \<and> cinner v (C k *s X k) = 0" for k
          using X[of k] mult by (auto simp: cinner_scale_right)
        show "cinner (Y j) (Y k) \<noteq> 0" if "cinner (C j *s X j) (C k *s X k) = 0" for j k
        proof -
          have "cinner (X j) (X k) = 0" using that C0[of j] C0[of k] by (simp add: cinner_scale_left cinner_scale_right)
          thus ?thesis using n by blast
        qed
      qed
    qed
  next
    fix e :: "'d \<Rightarrow> complex ^ 'd" and s :: "nat \<Rightarrow> nat"
    assume e: "\<And>i p. cinner (e i) (e p) = (if i = p then 1 else 0)" and X: "\<And>k. \<exists>i c. X k = c *s e i" and s: "strict_mono s"
    show "\<not> (\<forall>j l. cinner (X j) (X l) = 0 \<longrightarrow> (\<lambda>n. (cmod (cinner (x (s n) j) (x (s n) l)))\<^sup>2 / t (s n)) \<longlonglongrightarrow> 0)"
    proof
      assume small: "\<forall>j l. cinner (X j) (X l) = 0 \<longrightarrow> (\<lambda>n. (cmod (cinner (x (s n) j) (x (s n) l)))\<^sup>2 / t (s n)) \<longlonglongrightarrow> 0"
      have l: "t \<longlonglongrightarrow> 0" "(\<lambda>n. x n k) \<longlonglongrightarrow> X k" "(\<lambda>n. y n k) \<longlonglongrightarrow> Y k" and w: "t n \<noteq> 0" "\<exists>w. weighted_decomposition (t n) (x n) (y n) w" for n k
        using L unfolding decomposition_limit_def by (simp_all only: simp_thms)
      have "decomposition_limit (\<lambda>n. t (s n)) (\<lambda>n. x (s n)) (\<lambda>n. y (s n)) X Y"
        unfolding decomposition_limit_def by (intro conjI allI w subsequence_limit[OF l(1) s] subsequence_limit[OF l(2) s] subsequence_limit[OF l(3) s])
      then obtain r' b' C' where r': "strict_mono r'" and b': "\<And>n k. cmod (b' n k) = 1" and C': "\<And>k. cmod (C' k) = 1"
        and Z': "zero_limit (\<lambda>n. t (s (r' n))) (\<lambda>n k. b' n k *s x (s (r' n)) k) (\<lambda>n. y (s (r' n))) (\<lambda>k. C' k *s X k) Y"
        using decomposition_limit_normal[OF _ d2] by blast
      show False
      proof (rule limit_without_small_overlaps[OF Z' d e _ strict_mono_id])
        show "\<exists>i c. C' k *s X k = c *s e i" for k using X[of k] by (metis vec.scale_scale)
        fix j l assume "cinner (C' j *s X j) (C' l *s X l) = 0"
        hence "cinner (X j) (X l) = 0" using C'[of j] C'[of l] by (auto simp: cinner_scale_left cinner_scale_right)
        hence "(\<lambda>n. (cmod (cinner (x (s (r' n)) j) (x (s (r' n)) l)))\<^sup>2 / t (s (r' n))) \<longlonglongrightarrow> 0"
          using subsequence_limit[OF small[rule_format] r'] by blast
        thus "(\<lambda>n. (cmod (cinner (b' (id n) j *s x (s (r' (id n))) j) (b' (id n) l *s x (s (r' (id n))) l)))\<^sup>2 / t (s (r' (id n)))) \<longlonglongrightarrow> 0"
          by (simp add: cinner_scale_left cinner_scale_right norm_mult b')
      qed
    qed
  }
qed

end

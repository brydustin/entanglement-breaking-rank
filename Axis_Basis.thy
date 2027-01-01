theory Axis_Basis
  imports Equal_Or_Orthogonal_Axes
begin

section \<open>The axes form an orthonormal basis\<close>

lemma axes_Im_less_one:
  assumes A: "axis_system N a b g h" and k: "axes N a b k c d"
  shows "\<bar>Im (val g h c * cnj (val g h d))\<bar> < 1"
proof -
  have N: "k \<in> N" and e: "c = a k \<and> d = b k \<or> c = b k \<and> d = a k" using k unfolding axes_def by blast+
  have B: "\<bar>Im (val g h (a k) * cnj (val g h (b k)))\<bar> < 1" using axis_systemD(5)[OF A N] by blast
  have "Im (val g h (b k) * cnj (val g h (a k))) = - Im (val g h (a k) * cnj (val g h (b k)))" by simp
  hence B': "\<bar>Im (val g h (b k) * cnj (val g h (a k)))\<bar> < 1" using B by linarith
  show ?thesis using e
  proof (elim disjE conjE)
    assume e: "c = a k" "d = b k"
    show ?thesis unfolding e by (rule B)
  next
    assume e: "c = b k" "d = a k"
    show ?thesis unfolding e by (rule B')
  qed
qed

theorem axis_basis:
  assumes A: "axis_system N a b g h"
  shows "\<exists>E :: 6 \<Rightarrow> real ^ 6. (\<forall>i j. E i \<bullet> E j = (if i = j then 1 else 0)) \<and> (\<forall>i. cmod (val g h (E i)) = 1) \<and>
     (\<forall>i j. i \<noteq> j \<longrightarrow> Im (val g h (E i) * cnj (val g h (E j))) \<noteq> 0 \<longrightarrow>
        (\<exists>k c d. axes N a b k c d \<and> (c = E i \<or> c = - E i) \<and> (d = E j \<or> d = - E j))) \<and>
     (\<forall>i j l. i \<noteq> j \<longrightarrow> i \<noteq> l \<longrightarrow> j \<noteq> l \<longrightarrow> Im (val g h (E i) * cnj (val g h (E j))) \<noteq> 0 \<or> Im (val g h (E i) * cnj (val g h (E l))) \<noteq> 0)"
proof -
  let ?f = "val g h"
  note AD = axis_systemD[OF A]
  define X where "X = a ` N \<union> b ` N"
  have fX: "finite X" unfolding X_def using AD(1) by simp
  have Xa: "\<exists>k d. axes N a b k x d" if "x \<in> X" for x using that unfolding X_def axes_def by blast
  have aX: "c \<in> X \<and> d \<in> X" if "axes N a b k c d" for k c d using that unfolding X_def axes_def by blast
  have X1: "x \<bullet> x = 1" "cmod (?f x) = 1" if "x \<in> X" for x using Xa[OF that] axesD(1,4)[OF A] by blast+
  have XX: "x = y \<or> x = - y \<or> x \<bullet> y = 0" if xy: "x \<in> X" "y \<in> X" for x y
  proof -
    obtain k d l d' where k: "axes N a b k x d" and l: "axes N a b l y d'" using Xa[OF xy(1)] Xa[OF xy(2)] by blast
    show ?thesis
    proof (cases "k = l")
      case True
      have "x = y \<or> x = d'" using k l unfolding axes_def True by (elim conjE disjE) simp_all
      thus ?thesis using axesD(3)[OF A l, THEN inner_zero_commute] by (elim disjE) simp_all
    next
      case False
      thus ?thesis using axes_equal_or_orthogonal[OF A k l False] by metis
    qed
  qed
  define F where "F = {T. T \<subseteq> X \<and> pairwise orthogonal T}"
  have "finite F" "{} \<in> F" unfolding F_def using fX by simp_all
  then obtain S where SF: "S \<in> F" and mF: "\<And>T. T \<in> F \<Longrightarrow> S \<subseteq> T \<Longrightarrow> S = T"
    using finite_has_maximal[of F] by (metis empty_iff)
  have S: "S \<subseteq> X" "pairwise orthogonal S" using SF unfolding F_def by blast+
  have mx: "S = T" if "T \<subseteq> X" "pairwise orthogonal T" "S \<subseteq> T" for T using mF[OF _ that(3)] that(1,2) unfolding F_def by blast
  have fS: "finite S" using S(1) fX finite_subset by blast
  have cover: "\<exists>s\<in>S. x = s \<or> x = - s" if x: "x \<in> X" for x
  proof (rule ccontr)
    assume no: "\<not> ?thesis"
    have "x \<bullet> s = 0" if "s \<in> S" for s using XX[OF x, of s] S(1) that no by blast
    hence "pairwise orthogonal (insert x S)" using S(2) unfolding pairwise_insert by (simp add: orthogonal_def inner_commute)
    hence "S = insert x S" using mx[of "insert x S"] S(1) x by blast
    thus False using no by blast
  qed
  have SS: "s \<bullet> s' = (if s = s' then 1 else 0)" if "s \<in> S" "s' \<in> S" for s s'
    using S(2) X1(1)[of s] S(1) that unfolding pairwise_def orthogonal_def by auto
  have zero: "?f z = 0" if z: "\<And>s. s \<in> S \<Longrightarrow> z \<bullet> s = 0" for z
  proof -
    have zX: "x \<bullet> z = 0" if "x \<in> X" for x using cover[OF that] z by (auto simp: inner_commute)
    have i: "Im (?f z * cnj (?f y)) = 0" for y
    proof (subst AD(7), rule sum.neutral, rule ballI)
      fix k assume "k \<in> N"
      hence e: "a k \<bullet> z = 0" "b k \<bullet> z = 0" using zX unfolding X_def by blast+
      show "Im (?f (a k) * cnj (?f (b k))) * ((a k \<bullet> z) * (b k \<bullet> y) - (b k \<bullet> z) * (a k \<bullet> y)) = 0" unfolding e by simp
    qed
    have "h \<bullet> z = 0" using i[of g] unfolding val_def AD(2) inner_commute[of h g] AD(4) by simp
    moreover have "g \<bullet> z = 0" using i[of h] unfolding val_def AD(3,4) by simp
    ultimately show ?thesis unfolding val_def by (simp add: complex_eq_iff)
  qed
  have expand: "u \<bullet> v = (\<Sum>s\<in>S. (u \<bullet> s) * (v \<bullet> s))" if u: "u \<in> {g, h}" for u v
  proof -
    define r where "r = v - (\<Sum>s\<in>S. (v \<bullet> s) *\<^sub>R s)"
    have "r \<bullet> s' = 0" if s': "s' \<in> S" for s'
    proof -
      have "(\<Sum>s\<in>S. (v \<bullet> s) *\<^sub>R s) \<bullet> s' = (\<Sum>s\<in>S. if s = s' then v \<bullet> s else 0)"
        unfolding inner_sum_left by (rule sum.cong[OF refl]) (simp add: SS s')
      also have "\<dots> = v \<bullet> s'" using fS s' by simp
      finally show ?thesis unfolding r_def by (simp add: inner_diff_left)
    qed
    hence "?f r = 0" by (rule zero)
    hence "u \<bullet> r = 0" using u unfolding val_def by (auto simp: complex_eq_iff)
    thus ?thesis unfolding r_def by (simp add: inner_diff_right inner_sum_right mult.commute)
  qed
  have "real (card S) = (\<Sum>s\<in>S. (cmod (?f s))\<^sup>2)" using X1(2) S(1) by (simp add: subset_iff)
  also have "\<dots> = (\<Sum>s\<in>S. (g \<bullet> s) * (g \<bullet> s)) + (\<Sum>s\<in>S. (h \<bullet> s) * (h \<bullet> s))"
    unfolding cmod_power2 val_def sum.distrib[symmetric] by (simp add: power2_eq_square)
  also have "\<dots> = 6" using expand[of g g] expand[of h h] AD(2,3) by simp
  finally have "card S = 6" by simp
  hence "card (UNIV :: 6 set) = card S" by simp
  then obtain E :: "6 \<Rightarrow> real ^ 6" where E: "bij_betw E UNIV S" using finite_same_card_bij[OF finite fS] by blast
  have ES: "E i \<in> S" for i using E unfolding bij_betw_def by blast
  have Ei: "E i = E j \<longleftrightarrow> i = j" for i j using E unfolding bij_betw_def inj_on_def by blast
  have EE: "E i \<bullet> E j = (if i = j then 1 else 0)" for i j unfolding SS[OF ES ES] Ei ..
  have E1: "cmod (?f (E i)) = 1" for i using X1(2) S(1) ES by blast
  have cov: "c = E i \<or> c = - E i" if c: "c \<in> X" "c \<bullet> E i \<noteq> 0" for c i
  proof -
    obtain s where s: "s \<in> S" "c = s \<or> c = - s" using cover[OF c(1)] by blast
    hence "s \<bullet> E i \<noteq> 0" using c(2) by auto
    hence "s = E i" using SS[OF s(1) ES] by (metis)
    thus ?thesis using s(2) by simp
  qed
  have pairs: "\<exists>k c d. axes N a b k c d \<and> (c = E i \<or> c = - E i) \<and> (d = E j \<or> d = - E j)" if "Im (?f (E i) * cnj (?f (E j))) \<noteq> 0" for i j
    using axes_exist[OF A that] aX cov by metis
  have less: "(Im (?f (E i) * cnj (?f (E j))))\<^sup>2 < 1" for i j
  proof (cases "Im (?f (E i) * cnj (?f (E j))) = 0")
    case False
    obtain k c d where k: "axes N a b k c d" and cd: "c = E i \<or> c = - E i" "d = E j \<or> d = - E j" using pairs[OF False] by blast
    have neg: "?f (- x) = - ?f x" for x unfolding val_def by (simp add: complex_eq_iff)
    have "Im (?f c * cnj (?f d)) = Im (?f (E i) * cnj (?f (E j))) \<or> Im (?f c * cnj (?f d)) = - Im (?f (E i) * cnj (?f (E j)))"
      using cd by (elim disjE) (simp_all only: neg complex_cnj_minus mult_minus_left mult_minus_right minus_minus uminus_complex.sel, simp_all)
    hence "\<bar>Im (?f (E i) * cnj (?f (E j)))\<bar> < 1" using axes_Im_less_one[OF A k] by linarith
    thus ?thesis by (simp add: abs_square_less_1)
  qed simp
  have three: "Im (?f (E i) * cnj (?f (E j))) \<noteq> 0 \<or> Im (?f (E i) * cnj (?f (E l))) \<noteq> 0" if ij: "i \<noteq> j" and il: "i \<noteq> l" and jl: "j \<noteq> l" for i j l
  proof (rule ccontr)
    assume no: "\<not> ?thesis"
    define t where "t m = (Re (?f (E i) * cnj (?f (E m))))\<^sup>2 - (Im (?f (E i) * cnj (?f (E m))))\<^sup>2" for m
    have t: "t m = 1 - 2 * (Im (?f (E i) * cnj (?f (E m))))\<^sup>2" for m unfolding t_def using units_re_im[OF E1[of i] E1[of m]] by linarith
    have iso: "(\<Sum>m\<in>UNIV. t m) = 0"
    proof -
      have b: "(\<Sum>m\<in>UNIV. F (E m)) = (\<Sum>s\<in>S. F s)" for F :: "real ^ 6 \<Rightarrow> real" by (rule sum.reindex_bij_betw[OF E])
      let ?x = "Re (?f (E i))" and ?y = "Im (?f (E i))"
      have "(\<Sum>m\<in>UNIV. t m) = (\<Sum>s\<in>S. (?x\<^sup>2 - ?y\<^sup>2) * ((g \<bullet> s) * (g \<bullet> s)) + (?y\<^sup>2 - ?x\<^sup>2) * ((h \<bullet> s) * (h \<bullet> s)) + 4 * ?x * ?y * ((g \<bullet> s) * (h \<bullet> s)))"
        unfolding b[symmetric] t_def by (rule sum.cong[OF refl]) (simp add: val_def power2_eq_square algebra_simps)
      also have "\<dots> = (?x\<^sup>2 - ?y\<^sup>2) * (g \<bullet> g) + (?y\<^sup>2 - ?x\<^sup>2) * (h \<bullet> h) + 4 * ?x * ?y * (g \<bullet> h)"
        using expand[of g g] expand[of h h] expand[of g h] by (simp add: sum.distrib sum_distrib_left)
      also have "\<dots> = 0" unfolding AD(2-4) by simp
      finally show ?thesis .
    qed
    let ?T = "UNIV - {i, j, l}"
    have cT: "card ?T = 3" using ij il jl by (simp add: card_Diff_subset)
    have "Im (?f (E i) * cnj (?f (E i))) = 0" by simp
    hence one: "t i = 1" "t j = 1" "t l = 1" using no t by simp_all
    have "(\<Sum>m\<in>UNIV. t m) = (\<Sum>m\<in>{i, j, l}. t m) + (\<Sum>m\<in>?T. t m)" by (simp add: sum.subset_diff[of "{i, j, l}" UNIV] add.commute)
    hence "(\<Sum>m\<in>?T. t m) = - 3" using iso one ij il jl by simp
    moreover have "(\<Sum>m\<in>?T. - 1) < (\<Sum>m\<in>?T. t m)"
    proof (rule sum_strict_mono)
      show "?T \<noteq> {}" using cT by (metis card.empty zero_neq_numeral)
      show "- 1 < t m" for m using less[of i m] unfolding t by linarith
    qed simp
    ultimately show False using cT by simp
  qed
  show ?thesis using EE E1 pairs three by blast
qed

end

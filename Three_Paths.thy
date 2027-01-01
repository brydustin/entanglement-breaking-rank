theory Three_Paths
  imports Common_Outputs
begin

section \<open>Two relations with a late first difference\<close>

text \<open>The symbols are $u_0,\dots,u_{r-1}$ and three paths $A$, $B$, $C$ with $l$, $l-1$, and $l+r$ symbols. The two relations
differ in one arrow, from the last symbol of $A$ to the first symbol of $C$.\<close>

datatype place = PA nat | PB nat | PC nat | PU nat

fun arrows :: "nat \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> place \<Rightarrow> place \<Rightarrow> bool" where
  "arrows r l f (PA i) s = (if Suc i < l then s = PA (Suc i) else s = PA 0 \<or> (\<exists>t<r. s = PU t) \<or> (f \<and> s = PC 0))"
| "arrows r l f (PB i) s = (if Suc (Suc i) < l then s = PB (Suc i) else s = PB 0 \<or> s = PU 0 \<or> s = PC 0)"
| "arrows r l f (PC i) s = (if Suc i < l + r then s = PC (Suc i) else s = PB 0 \<or> s = PA 0)"
| "arrows r l f (PU t) s = (s = PA 0 \<or> (if Suc t < r then s = PU (Suc t) else s = PC 0))"

definition places :: "nat \<Rightarrow> nat \<Rightarrow> place set" where
  "places r l = PA ` {..<l} \<union> PB ` {..<l - 1} \<union> PC ` {..<l + r} \<union> PU ` {..<r}"

lemma in_places [simp]: "PA i \<in> places r l \<longleftrightarrow> i < l" "PB i \<in> places r l \<longleftrightarrow> i < l - 1" "PC i \<in> places r l \<longleftrightarrow> i < l + r" "PU i \<in> places r l \<longleftrightarrow> i < r"
  by (auto simp: places_def)

lemma card_places: "1 \<le> l \<Longrightarrow> card (places r l) = 3 * l + 2 * r - 1" "finite (places r l)"
proof -
  show "finite (places r l)" by (simp add: places_def)
  assume l: "1 \<le> l"
  have "card (places r l) = card (PA ` {..<l}) + card (PB ` {..<l - 1}) + card (PC ` {..<l + r}) + card (PU ` {..<r})"
    unfolding places_def by (subst card_Un_disjoint; (auto)[1])+
  also have "\<dots> = l + (l - 1) + (l + r) + r" by (simp add: card_image inj_on_def)
  finally show "card (places r l) = 3 * l + 2 * r - 1" using l by simp
qed

lemma arrows_places: "1 \<le> r \<Longrightarrow> 2 \<le> l \<Longrightarrow> x \<in> places r l \<Longrightarrow> arrows r l f x z \<Longrightarrow> z \<in> places r l"
  by (cases x) (auto split: if_splits)

lemma arrows_total: "\<exists>z. arrows r l f x z"
  by (cases x) auto

lemma arrows_mono: "arrows r l False x z \<Longrightarrow> arrows r l f x z"
  by (cases x) (auto split: if_splits)

subsection \<open>Counting passes\<close>

text \<open>After $a$, $b$, $g$ passes through $A$, $B$, $C$ and $w$ passes through symbols $u_t$, the time is
$al+b(l-1)+g(l+r)+w$ plus the position on the current path. Since at most $r$ consecutive passes go through symbols $u_t$, the
number $w$ is bounded in terms of $a+b$.\<close>

fun position :: "place \<Rightarrow> nat" where
  "position (PA i) = i" | "position (PB i) = i" | "position (PC i) = i" | "position (PU t) = 0"

fun kind :: "place \<Rightarrow> nat" where
  "kind (PA i) = 0" | "kind (PB i) = 1" | "kind (PC i) = 2" | "kind (PU t) = 3"

fun run_bound :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> place \<Rightarrow> bool" where
  "run_bound r n w (PU t) = (w + r \<le> r * n + t)"
| "run_bound r n w s = (w \<le> r * n)"

definition passes :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> place \<Rightarrow> bool" where
  "passes r l c K a b g w s \<longleftrightarrow> s \<in> places r l \<and> K = a * l + b * (l - 1) + g * (l + r) + w + position s \<and> run_bound r (a + b + c) w s"

lemma passes_step:
  assumes p: "passes r l c K a b g w s" and e: "arrows r l False s s'" and r: "1 \<le> r" and l: "2 \<le> l"
  shows "passes r l c (Suc K) a b g w s' \<and> kind s' = kind s
    \<or> passes r l c (Suc K) (Suc a) b g w s' \<and> kind s = 0 \<and> kind s' \<in> {0, 3}
    \<or> passes r l c (Suc K) a (Suc b) g w s' \<and> kind s = 1
    \<or> passes r l c (Suc K) a b (Suc g) w s' \<and> kind s = 2 \<and> kind s' \<in> {0, 1}
    \<or> passes r l c (Suc K) a b g (Suc w) s' \<and> kind s = 3 \<and> kind s' \<in> {0, 2, 3}"
proof -
  obtain l' where l': "l = Suc l'" "1 \<le> l'" using l by (cases l) auto
  show ?thesis
  proof (cases s)
    case (PA i)
    show ?thesis
    proof (cases "Suc i < l")
      case True thus ?thesis using p e PA by (simp add: passes_def)
    next
      case False
      hence "i = l'" using p PA l' by (simp add: passes_def)
      hence "passes r l c (Suc K) (Suc a) b g w s'" using p e PA False r l' by (auto simp: passes_def algebra_simps)
      thus ?thesis using e PA False by auto
    qed
  next
    case (PB i)
    show ?thesis
    proof (cases "Suc (Suc i) < l")
      case True thus ?thesis using p e PB by (simp add: passes_def)
    next
      case False
      hence "Suc i = l'" using p PB l' by (simp add: passes_def)
      hence "passes r l c (Suc K) a (Suc b) g w s'" using p e PB False r l' by (auto simp: passes_def algebra_simps)
      thus ?thesis using e PB False by auto
    qed
  next
    case (PC i)
    show ?thesis
    proof (cases "Suc i < l + r")
      case True thus ?thesis using p e PC by (simp add: passes_def)
    next
      case False
      hence "Suc i = l + r" using p PC by (simp add: passes_def)
      hence "passes r l c (Suc K) a b (Suc g) w s'" using p e PC False r l l' by (auto simp: passes_def algebra_simps)
      thus ?thesis using e PC False by auto
    qed
  next
    case (PU t)
    hence t: "t < r" "w + r \<le> r * (a + b + c) + t" "K = a * l + b * (l - 1) + g * (l + r) + w" using p by (simp_all add: passes_def)
    have "passes r l c (Suc K) a b g (Suc w) s'"
    proof -
      consider "s' = PA 0" | "s' = PU (Suc t)" "Suc t < r" | "s' = PC 0" using e PU by (auto split: if_splits)
      thus ?thesis using t l r by cases (simp_all add: passes_def)
    qed
    thus ?thesis using e PU by (auto split: if_splits)
  qed
qed

abbreviation reach :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> place \<Rightarrow> place \<Rightarrow> bool" where
  "reach r l k \<equiv> (arrows r l False) ^^ k"

lemma passes_from_C:
  assumes r: "1 \<le> r" and l: "2 \<le> l"
  shows "reach r l k (PC 0) s \<Longrightarrow> \<exists>a b g w. passes r l 0 k a b g w s \<and> (kind s = 2 \<and> a = 0 \<and> b = 0 \<and> g = 0 \<and> w = 0 \<or> 1 \<le> g)"
proof (induction k arbitrary: s)
  case 0
  hence "passes r l 0 0 0 0 0 0 s \<and> kind s = 2" using l by (auto simp: passes_def)
  thus ?case by blast
next
  case (Suc k)
  then obtain q where q: "reach r l k (PC 0) q" "arrows r l False q s" by (auto simp only: relpowp_last)
  obtain a b g w where i: "passes r l 0 k a b g w q" "kind q = 2 \<and> a = 0 \<and> b = 0 \<and> g = 0 \<and> w = 0 \<or> 1 \<le> g" using Suc.IH[OF q(1)] by blast
  from passes_step[OF i(1) q(2) r l] show ?case
  proof (elim disjE conjE)
    assume "passes r l 0 (Suc k) a b (Suc g) w s" thus ?thesis by (intro exI[of _ a] exI[of _ b] exI[of _ "Suc g"] exI[of _ w]) simp
  qed (use i(2) in \<open>auto\<close>)
qed

lemma passes_from_A:
  assumes r: "1 \<le> r" and l: "2 \<le> l" and h: "h < l"
  shows "reach r l k (PA h) s \<Longrightarrow> \<exists>a b g w. passes r l 0 (k + h) a b g w s \<and> (kind s = 0 \<and> a = 0 \<and> b = 0 \<and> g = 0 \<and> w = 0 \<or> 1 \<le> a)"
proof (induction k arbitrary: s)
  case 0
  hence "passes r l 0 (0 + h) 0 0 0 0 s \<and> kind s = 0" using h by (auto simp: passes_def)
  thus ?case by blast
next
  case (Suc k)
  then obtain q where q: "reach r l k (PA h) q" "arrows r l False q s" by (auto simp only: relpowp_last)
  obtain a b g w where i: "passes r l 0 (k + h) a b g w q" "kind q = 0 \<and> a = 0 \<and> b = 0 \<and> g = 0 \<and> w = 0 \<or> 1 \<le> a" using Suc.IH[OF q(1)] by blast
  from passes_step[OF i(1) q(2) r l] show ?case
  proof (elim disjE conjE)
    assume "passes r l 0 (Suc (k + h)) (Suc a) b g w s" thus ?thesis by (intro exI[of _ "Suc a"] exI[of _ b] exI[of _ g] exI[of _ w]) simp
  qed (use i(2) in \<open>auto\<close>)
qed

definition outputs_A :: "nat \<Rightarrow> place \<Rightarrow> bool" where
  "outputs_A r u \<longleftrightarrow> u = PA 0 \<or> (\<exists>t<r. u = PU t)"

lemma passes_from_outputs_A:
  assumes r: "1 \<le> r" and l: "2 \<le> l" and u: "outputs_A r u"
  shows "reach r l k u s \<Longrightarrow> \<exists>a b g w. passes r l 1 k a b g w s \<and> (1 \<le> b \<longrightarrow> 1 \<le> g) \<and> (1 \<le> g \<longrightarrow> 1 \<le> w) \<and> (kind s = 1 \<longrightarrow> 1 \<le> g) \<and> (kind s = 2 \<longrightarrow> 1 \<le> w)"
proof (induction k arbitrary: s)
  case 0
  hence "passes r l 1 0 0 0 0 0 s \<and> kind s \<noteq> 1 \<and> kind s \<noteq> 2" using l u by (auto simp: passes_def outputs_A_def)
  thus ?case by (intro exI[of _ 0]) simp
next
  case (Suc k)
  then obtain q where q: "reach r l k u q" "arrows r l False q s" by (auto simp only: relpowp_last)
  obtain a b g w where i: "passes r l 1 k a b g w q" "1 \<le> b \<longrightarrow> 1 \<le> g" "1 \<le> g \<longrightarrow> 1 \<le> w" "kind q = 1 \<longrightarrow> 1 \<le> g" "kind q = 2 \<longrightarrow> 1 \<le> w"
    using Suc.IH[OF q(1)] by blast
  from passes_step[OF i(1) q(2) r l] show ?case
  proof (elim disjE)
    assume "passes r l 1 (Suc k) a b g w s \<and> kind s = kind q"
    thus ?thesis using i(2-) by (intro exI[of _ a] exI[of _ b] exI[of _ g] exI[of _ w]) simp
  next
    assume "passes r l 1 (Suc k) (Suc a) b g w s \<and> kind q = 0 \<and> kind s \<in> {0, 3}"
    thus ?thesis using i(2-) by (intro exI[of _ "Suc a"] exI[of _ b] exI[of _ g] exI[of _ w]) auto
  next
    assume "passes r l 1 (Suc k) a (Suc b) g w s \<and> kind q = 1"
    thus ?thesis using i(2-) by (intro exI[of _ a] exI[of _ "Suc b"] exI[of _ g] exI[of _ w]) auto
  next
    assume "passes r l 1 (Suc k) a b (Suc g) w s \<and> kind q = 2 \<and> kind s \<in> {0, 1}"
    thus ?thesis using i(2-) by (intro exI[of _ a] exI[of _ b] exI[of _ "Suc g"] exI[of _ w]) auto
  next
    assume "passes r l 1 (Suc k) a b g (Suc w) s \<and> kind q = 3 \<and> kind s \<in> {0, 2, 3}"
    thus ?thesis using i(2-) by (intro exI[of _ a] exI[of _ b] exI[of _ g] exI[of _ "Suc w"]) auto
  qed
qed

subsection \<open>Entry times\<close>

text \<open>A symbol with two different predecessors is $A_0$, $B_0$, $C_0$, or some $u_t$.\<close>

definition entry :: "place \<Rightarrow> bool" where
  "entry s \<longleftrightarrow> s = PA 0 \<or> s = PB 0 \<or> s = PC 0 \<or> (\<exists>t. s = PU t)"

lemma two_predecessors: "arrows r l f p w \<Longrightarrow> arrows r l f q w \<Longrightarrow> p \<noteq> q \<Longrightarrow> entry w"
  by (cases p; cases q) (auto simp: entry_def split: if_splits)

lemma first_meeting:
  assumes c: "common_output E k x y" and ne: "x \<noteq> y"
  shows "\<exists>j p q w. Suc j \<le> k \<and> (E ^^ j) x p \<and> (E ^^ j) y q \<and> E p w \<and> E q w \<and> p \<noteq> q"
proof -
  define m where "m = (LEAST k. common_output E k x y)"
  have m: "common_output E m x y" unfolding m_def by (rule LeastI[of _ k]) (rule c)
  have mk: "m \<le> k" unfolding m_def by (rule Least_le) (rule c)
  have "m \<noteq> 0" using m ne common_output_0 by metis
  then obtain j where j: "m = Suc j" by (cases m) auto
  obtain w where "(E ^^ Suc j) x w" "(E ^^ Suc j) y w" using m unfolding j common_output_def by blast
  then obtain p q where pq: "(E ^^ j) x p" "E p w" "(E ^^ j) y q" "E q w" unfolding relpowp_last by blast
  have "\<not> common_output E j x y" using not_less_Least[of j "\<lambda>k. common_output E k x y"] j by (simp add: m_def)
  hence "p \<noteq> q" using pq by (auto simp: common_output_def)
  thus ?thesis using pq mk j by blast
qed

lemma passes_entry: "entry s \<Longrightarrow> passes r l c K a b g w s \<Longrightarrow> K = a * l + b * (l - 1) + g * (l + r) + w \<and> w \<le> r * (a + b + c)"
  by (auto simp: entry_def passes_def)

lemma time_form:
  fixes K l :: nat
  assumes l: "1 \<le> l" and K: "K = a * l + b * (l - 1) + g * (l + r) + w" and w: "w \<le> r * (a + b + c)" and b: "b \<le> r * g + w"
  shows "\<exists>e. K = (a + b + g) * l + e \<and> e \<le> r * (a + b + g + c)"
proof -
  obtain l' where l': "l = Suc l'" using l by (cases l) auto
  have "K = (a + b + g) * l + (r * g + w - b)" using K b unfolding l' by (simp add: algebra_simps)
  moreover have "r * g + w - b \<le> r * (a + b + g + c)" using w by (simp add: algebra_simps)
  ultimately show ?thesis by blast
qed

lemma entry_from_C:
  assumes r: "1 \<le> r" and l: "2 \<le> l" and s: "reach r l k (PC 0) s" "entry s" and k: "1 \<le> k" "k < (r + 2) * l - 1"
  shows "\<exists>m e. k = m * l + e \<and> e \<le> r * m"
proof -
  obtain a b g w where p: "passes r l 0 k a b g w s" "kind s = 2 \<and> a = 0 \<and> b = 0 \<and> g = 0 \<and> w = 0 \<or> 1 \<le> g" using passes_from_C[OF r l s(1)] by blast
  note e' = passes_entry[OF s(2) p(1)]
  note e = conjunct1[OF e'] conjunct2[OF e']
  have g: "1 \<le> g" using p(2) e k(1) by auto
  have "b \<le> r * g + w"
  proof (rule ccontr)
    assume "\<not> b \<le> r * g + w"
    moreover have "r * 1 \<le> r * g" using g by (rule mult_le_mono2)
    ultimately have "r + 1 \<le> b" by linarith
    hence "(r + 1) * (l - 1) + 1 * (l + r) \<le> b * (l - 1) + g * (l + r)" using g by (intro add_mono mult_le_mono1)
    also have "\<dots> \<le> k" unfolding e(1) by simp
    also have "(r + 1) * (l - 1) + 1 * (l + r) = (r + 2) * l - 1" using l by (cases l) (simp_all add: algebra_simps)
    finally show False using k(2) by linarith
  qed
  from time_form[of l k a b g r w 0, OF _ _ _ this] e l show ?thesis by auto
qed

lemma entry_from_outputs_A:
  assumes r: "1 \<le> r" and l: "2 \<le> l" and u: "outputs_A r u" and s: "reach r l k u s" "entry s" and k: "k \<le> (r + 2) * l - 1"
  shows "\<exists>m e. k = m * l + e \<and> e \<le> r * (m + 1)"
proof -
  obtain a b g w where p: "passes r l 1 k a b g w s" "1 \<le> b \<longrightarrow> 1 \<le> g" "1 \<le> g \<longrightarrow> 1 \<le> w" using passes_from_outputs_A[OF r l u s(1)] by blast
  note e' = passes_entry[OF s(2) p(1)]
  note e = conjunct1[OF e'] conjunct2[OF e']
  have "b \<le> r * g + w"
  proof (rule ccontr)
    assume b: "\<not> b \<le> r * g + w"
    hence g: "1 \<le> g" "1 \<le> w" using p(2,3) by auto
    have "r * 1 \<le> r * g" using g(1) by (rule mult_le_mono2)
    hence "r + 2 \<le> b" using b g(2) by linarith
    hence "(r + 2) * (l - 1) + 1 * (l + r) \<le> b * (l - 1) + g * (l + r)" using g by (intro add_mono mult_le_mono1)
    also have "\<dots> \<le> k" unfolding e(1) by simp
    also have "(r + 2) * (l - 1) + 1 * (l + r) = (r + 2) * l + (l - 2)" using l by (cases l) (simp_all add: algebra_simps)
    finally show False using k l by (cases "(r + 2) * l") simp_all
  qed
  from time_form[of l k a b g r w 1, OF _ _ _ this] e l show ?thesis by auto
qed

lemma entry_from_A:
  assumes r: "1 \<le> r" and l: "2 \<le> l" and h: "1 \<le> h" "h < l" and s: "reach r l k (PA h) s" "entry s"
  shows "\<exists>m\<ge>1. m * l + 1 \<le> k + h + m \<and> k + h \<le> m * l + r * m"
proof -
  obtain a b g w where p: "passes r l 0 (k + h) a b g w s" "kind s = 0 \<and> a = 0 \<and> b = 0 \<and> g = 0 \<and> w = 0 \<or> 1 \<le> a" using passes_from_A[OF r l h(2) s(1)] by blast
  note e' = passes_entry[OF s(2) p(1)]
  note e = conjunct1[OF e'] conjunct2[OF e']
  have a: "1 \<le> a" using p(2) e h(1) by auto
  obtain l' where l': "l = Suc l'" using l by (cases l) auto
  have "(a + b + g) * l + 1 \<le> k + h + (a + b + g)" using e a unfolding l' by (simp add: algebra_simps)
  moreover have "k + h \<le> (a + b + g) * l + r * (a + b + g)" using e unfolding l' by (simp add: algebra_simps)
  ultimately show ?thesis using a by (intro exI[of _ "a + b + g"]) simp
qed

end

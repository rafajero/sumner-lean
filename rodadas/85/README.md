# Rodada 85 · Uma inversão na espinha e a última folha na H3

O alvo de Sumner pede uma imersão de toda árvore orientada de ordem $n\ge2$ em todo torneio de ordem $2n-2$. A rodada demonstra a cota para a família obtida por uma inversão na R84. Para a H3 residual, demonstra uma condição suficiente para completar a última folha e identifica uma obstrução necessária. [Problema principal](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture) · [Enunciado da H3 residual](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture.R1.H3.R1.H3)

## A nova família

Na árvore de 17 vértices, a espinha passa a ser $0\leftarrow1\leftarrow2\to3\leftarrow4\leftarrow5\leftarrow6\to7\to8$. As outras arestas são $0\to9$, $0\to10$, $11\to0$, $12\to2$, $13\to6$, $8\to14$, $8\to15$ e $16\to8$. Acrescentamos $r$ folhas entrando em 0 e $s$ saindo de 8. O teorema `whole_reversal` verifica que só a aresta entre 3 e 4 mudou em relação à R84, inclusive quando os números de folhas diferem. [Definição e rótulos](Sumner_FamilyPivots85.lean) · [Orientação anterior](../84/README.md)

| Árvore | Ordem $n$ | Ordem suficiente do torneio |
|---|---:|---:|
| Quaisquer $r,s\ge0$ | $17+r+s$ | $32+2r+2s=2n-2$ |
| Quaisquer $r=s=t$ | $17+2t$ | $28+4t=2n-6$ |
| $r=s=3$ | 23 | 40 |

A prova poda as $s+2$ folhas que saem de 8. A árvore restante admite cota $2r+28$. Removendo também 8, a floresta admite $2r+20$, com o rótulo 16 ainda presente como vértice isolado. Quando há poucos sucessores disponíveis para o pivô 0, o sumidouro 3 recebe os dois ramos da árvore podada. O caso inicial da primeira cota usa o certificado de raiz com caminhos voltados para a raiz. Recolocar as folhas de 8 prova a cota de Sumner para $s\ge r+2$. [Poda e transferência](Sumner_Independent85.lean)

Para $s\le r+3$, os pivôs 0, 1 e 4 cobrem uma faixa de graus. Quando $r>s+13$, basta o pivô 0. Os graus suficientes para o pivô 4 são $2s+11$ de entrada e $2r+13$ de saída. O braço que entra no pivô 1 admite cota $2s+15$, inclusive nos três primeiros valores de $s$. Isso dá $2n-6$ em toda a diagonal. [Certificados dos braços](Sumner_ArmBudgets85.lean) · [Combinação das faixas](Sumner_Window85.lean)

## O que o corte da H3 fornece

Fixe uma folha e chame de $D$ a árvore podada dessa folha, incluindo todas as outras folhas. Para uma posição $u$ do pai, uma posição $x$ é **forçada** se toda imersão de $D$ com o pai em $u$ ocupa $x$. A folha pode ser colocada exatamente quando algum vizinho com a orientação exigida pode ser liberado em uma dessas imersões. O núcleo inteiro pode mudar de posição. [Critério de extensão](Sumner_ForcedCut85.lean)

* **Uso suficiente do corte.** Tome um conjunto não vazio $P$ de posições possíveis para o pai e um conjunto $S$ disjunto de $P$, com $|S|\le1$ e com algum vértice fora de $P\cup S$. Suponha que, para cada $u\in P$, haja duas imersões podadas com o pai em $u$ e que os vizinhos de $u$ com a orientação certa ocupados por ambas estejam em $P\cup S$. A condição de corte de H3 fornece um vizinho fora desse conjunto e a folha completa uma das duas cópias. O lema `gain_of_overlap_cut` cobre as duas orientações.
* **Consequência de uma falha.** Se não houver extensão e os dois lados de um corte tiverem pelo menos dois vértices, sendo todos os vértices de $P$ posições atingíveis do pai, haverá duas arestas com quatro extremos distintos na orientação pedida. Para cada aresta, o sítio externo está ocupado em toda imersão podada com o pai no extremo correspondente de $P$. O lema `forced_cut` explicita as duas incidências.
* **Critério pelo grau.** Em ordem $2n-2$, cada cópia podada deixa $n-1$ posições livres. Se o pai tem $d=n-1+j$ vizinhos no sentido oposto ao necessário, basta liberar $j+1$ posições distintas ocupadas na cópia inicial, mantendo o pai no mesmo lugar. Cada liberação pode usar uma cópia diferente. Quando $d=n-1$, duas imagens ocupadas distintas já bastam. [Lemas de liberação e diversidade](Sumner_ForcedCut85.lean)

## Teste na instância da R82

Usamos aqui a árvore original de 17 vértices da R82 e o torneio de 32 vértices daquela rodada. A folha removida é 15, ligada por $8\to15$. Na cópia inicial com sete folhas, todos os sucessores de 8 estão ocupados. Uma segunda cópia da árvore de 16 vértices mantém o pai em 8 e sua imagem encontra a primeira exatamente em $\{8,9\}$. Aplicando o corte com $P=\{8\}$ e $S=\{9\}$, obtemos uma cópia completa da árvore com os rótulos originais. A verificação direta encontra os seis destinos $0,1,3,5,10,11$ para a folha nessa segunda cópia. A R82 já demonstrara a existência de uma imersão completa e a necessidade de mover pelo menos três rótulos do núcleo a partir da colocação inicial. A contribuição desta rodada é uma prova pelo critério de corte, com as duas cópias especificadas. [Certificado da nova aplicação](Sumner_HallExample85.lean) · [Mínimo da R82](../82/Sumner_MoveMinimum.lean)

## Verificação e lacuna

O repositório usa Lean 4.8.0. Seis módulos foram recompilados. As 30 consultas de axiomas encontraram apenas `propext`, `Classical.choice` e `Quot.sound`. O kernel revalidou 723 declarações. Isso inclui os dois teoremas de universalidade, os lemas de corte e a imersão com os rótulos originais. [Consultas de axiomas](Sumner_Audit85.lean) · [Revalidação no kernel](Sumner_Replay85.lean) · [Saída da verificação](verification.log)

```sh
python rodadas/34/verify.py rodadas/85 --cached
python rodadas/85/verify85.py
```

Foram consultados os registros do problema e da H3, a H2 aceita, os lemas de Hall, pivôs, transferência e trocas das rodadas anteriores e os resultados de Hall finito e conjuntos de cardinalidade fixada na Mathlib. Dross e Havet dão critérios gerais de imersão, e Kühn, Mycroft e Osthus demonstram Sumner para ordens suficientemente grandes. As cotas acima são explícitas para todos os parâmetros da orientação descrita. [H2 aceita](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture.R1.H3.R1.H2) · [Hall finito na Mathlib](https://github.com/leanprover-community/mathlib4/blob/v4.8.0/Mathlib/Combinatorics/Hall/Finite.lean) · [Dross e Havet](https://doi.org/10.1016/j.jctb.2021.06.003) · [Kühn, Mycroft e Osthus](https://arxiv.org/abs/1010.4430)

Para a H3 geral, falta deduzir das hipóteses do problema que existe uma recolocação capaz de liberar um vizinho com a orientação certa. O próximo caso a atacar é o de um pai atingível com grau oposto $n-1$. Nesse caso, basta construir uma segunda imagem ocupada distinta, mantendo a posição do pai.

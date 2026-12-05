# Rodada 79 · Uma folha na posição liberada pelo pai

A conjectura de Sumner pede uma cópia de toda árvore orientada de ordem $n\ge2$ em todo torneio de ordem $2n-2$. Nesta rodada provamos um critério geral para usar a posição que um pai libera. Para a árvore de 17 vértices e o segundo torneio de 32 vértices da rodada 77, provamos que quaisquer cinco das vinte posições externas bastam para completar a árvore. O destino do pai pode depender das posições disponíveis. Deduzir um reparo das hipóteses de H3 para uma árvore e um torneio arbitrários continua em aberto. [Enunciado principal](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture) · [Etapa H3](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture.R1.H3.R1.H3)

## Uma folha prescrita e um bloco forçado

Um pai $q$ muda de $x$ para um destino legal $z\ne x$. Fixe uma de suas folhas $l$. Existe uma imersão completa, com o novo núcleo e $l$ em $x$, exatamente quando a aresta entre $z$ e $x$ tem a orientação exigida por $l$ e as folhas restantes admitem um emparelhamento depois de apagar $x$ de todas as suas listas. A direção $z\to x$ atende uma folha que sai do pai, enquanto $x\to z$ atende uma que entra nele. Para duas saídas e uma entrada, as demandas restantes são $(1,1)$ e $(2,0)$, respectivamente. A equivalência preserva cada rótulo e cada aresta da árvore. [Critério da posição liberada](Sumner_FixedSlot.lean)

Mais geralmente, suponha que $F$ seja um conjunto de folhas cujas opções pertencem a $Y$, com $|F|=|Y|$. Todo emparelhamento completo ocupa exatamente $Y$ com $F$. Para prescrever uma folha de fora de $F$ em $x$, é necessário e suficiente poder emparelhar $F$ e, separadamente, emparelhar as outras folhas com a prescrição, excluindo $Y$ de suas listas. Aplicar o critério da posição prescrita retira também $x$ de cada lista restante. A prova vale mesmo quando as folhas de $F$ têm listas diferentes. [Lemas saturated_image e tight_pin_iff](Sumner_FlexibleHall.lean)

## Os três destinos do pai 0

Na instância Twin, os oito outros vértices do núcleo ficam no lugar. A rodada 78 já tinha certificado imersões para os destinos 9, 10 e 11. As duas folhas de saída do pai 8, com rótulos 14 e 15 na árvore, ocupam necessariamente os dois lugares de $\{9,10,11\}$ diferentes de $z$. Isso vale para qualquer imersão com esse núcleo, mesmo antes de prescrever uma folha em 0. Fixamos a folha 11 na posição 0 para os destinos 9 e 10 e a folha 9 para o destino 11. As cinco folhas restantes devem usar posições externas. Três delas, com pais 2, 6 e 8, aceitam qualquer posição externa. [Bloco forçado e equivalência com a árvore original](Sumner_TwinSlots.lean) · [Certificados anteriores](../78/Sumner_ParentMoves17.lean)

Seja $W\subseteq\{12,\ldots,31\}$ o conjunto de posições externas disponíveis. Para cada destino o critério abaixo é necessário e suficiente para a imersão com a folha prescrita. Em todas as linhas é preciso $|W|\ge5$.

| Destino | Aresta da folha em 0 | Condição adicional sobre W |
|---:|---|---|
| 9 | 0 → 9 | Pelo menos duas posições entre 12 e 25 |
| 10 | 0 → 10 | Pelo menos duas posições entre 12 e 26 |
| 11 | 11 → 0 | Pelo menos uma posição entre 12 e 27 e outra entre 28 e 31 |

O lema de Hall usado aqui admite quaisquer números de folhas com três tipos de lista, $A$, $B$ e $A\cup B$. Se $a,b$ contam os dois grupos de orientação prescrita e $m$ conta todas as folhas, a condição exata é $a\le |A|$, $b\le |B|$ e $m\le |A\cup B|$. Ela também vale quando as duas listas se sobrepõem. [Lema geral flexible_iff](Sumner_FlexibleHall.lean) · [Aplicação capacity_iff](Sumner_AdaptiveFive.lean)

**Escolha do destino.** Se pelo menos duas das posições disponíveis estão entre 12 e 26, use 10. Caso contrário, entre as posições disponíveis há no máximo duas de 12 a 27, contando a posição 27. Com cinco posições ou mais, alguma está entre 28 e 31. Como esse último intervalo tem apenas quatro elementos, também há uma de 12 a 27. Isso permite usar 11. O mesmo conjunto $\{12,13,14,15,28\}$ permite os três destinos. Quatro posições externas nunca bastam, mesmo liberando todo o núcleo, pois restariam apenas dezesseis posições para dezessete vértices. [Teoremas common_five, adaptive_iff e five_necessary](Sumner_AdaptiveFive.lean)

## Alcance, referências e verificação

O lema de remoção do bloco e as desigualdades para as folhas flexíveis especializam o teorema clássico de Hall. Reutilizamos a prova finita da Mathlib e as equivalências de extensão e troca de núcleo do projeto. Consultamos o registro público, H3 e as rodadas 71, 73, 77 e 78. O ganho sobre as três cópias anteriores é a caracterização para todo $W$ e a garantia ótima após quaisquer quinze exclusões externas. O próximo passo é classificar em qual orientação falha cada destino quando o espaço total e o emparelhamento dos demais pais bastam, para comparar essas obstruções entre destinos legais. [Mathlib 4.8.0](https://github.com/leanprover-community/mathlib4/blob/v4.8.0/Mathlib/Combinatorics/Hall/Finite.lean) · [R71](../71/Sumner_HallRepair.lean) · [R73](../73/Sumner_UsefulSites.lean) · [R77](../77/README.md) · [R78](../78/README.md)

A partir da raiz do repositório, com o Lean 4.8.0 e o cache do projeto no caminho de busca, execute

```sh
python rodadas/34/verify.py rodadas/79 --cached
python rodadas/79/verify_five.py
```

O teste Python usa caminhos aumentantes a partir das arestas do torneio para os 15.504 subconjuntos externos de tamanho cinco e os três destinos. Ele também confere a equivalência adaptativa pela fórmula nos 1.048.576 subconjuntos externos. Os quatro módulos compilaram com Lean 4.8.0. A auditoria dos 13 teoremas públicos encontrou somente propext, Classical.choice e Quot.sound. O kernel revalidou 54 declarações lógicas. [Auditoria](Sumner_Audit79.lean) · [Replay](Sumner_Replay79.lean) · [Teste independente](verify_five.py) · [Resultado da execução](verification.log)

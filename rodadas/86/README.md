# Rodada 86 · A última folha de Sumner e a reserva de dois vértices

A conjectura de Sumner afirma que todo torneio de ordem $2n-2$ contém toda árvore orientada de ordem $n\ge2$. Esta rodada provou critérios de extensão nas duas orientações da última folha e identificou um limite da estratégia de reservar duas posições. A existência da extensão para toda árvore e todo torneio da H3 residual permanece aberta. [Conjectura](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture) · [H3 residual](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture.R1.H3.R1.H3)

## Grau na imagem do pai

Retire uma folha da árvore, mantendo todos os outros vértices. Fixe uma imersão $f$ dessa poda e escreva $v=f(p)$ para a imagem do pai da folha. Se falta uma aresta $p\to\ell$, conte em $k$ os vizinhos que apontam para $p$ na poda e em $d$ o grau de entrada de $v$ no torneio. Para $\ell\to p$, inverta as setas. Há $n-1$ posições livres. As imagens dos $k$ vizinhos são distintas delas e já pertencem à vizinhança de sentido oposto.

* Se $d<n-1+k$, a folha entra na cópia escolhida sem deslocamento.
* Se $d=n-1+k$, a cópia está bloqueada se e somente se a união das posições livres e das imagens dos $k$ vizinhos é exatamente a vizinhança de sentido oposto de $v$. Duas cópias com esse mesmo pai e uniões diferentes garantem a extensão em uma delas.

A prova usa $|V|-|X|$ posições livres para uma poda com conjunto de vértices $X$. Isso permite aplicar o lema também a outras ordens do torneio. [Critério e prova da igualdade](Sumner_RootDegree86.lean)

## Mover uma folha em outro pai

Suponha que outro pai $q$ tenha duas folhas pendentes, uma entrando e outra saindo. Para qualquer posição livre, uma dessas folhas pode ser levada até ela. A posição antiga da folha fica livre e estava fora do conjunto contado no limiar. Abaixo do limiar e na igualdade, basta manter a cópia inicial ou deslocar essa única folha. Se existem $t$ pares sem folhas em comum, a falha de todas as extensões força $d\ge n-1+k+t$. Cada par pode usar a mesma posição livre em uma cópia diferente.

Em qualquer grau, se a imagem de uma folha deslocável tem a orientação exigida em relação a $v$, a última folha pode ocupar essa posição assim que a primeira se move. A prova identifica o destino das duas folhas e preserva todos os demais rótulos. [Troca e cota com vários pares](Sumner_SiblingSwap86.lean)

## Reservar duas posições antes de imergir a poda

A hipótese adicional é que a poda possa ser imersa evitando qualquer par de vértices. Ela decorre, por exemplo, de uma cota já provada de $2n-4$ para essa poda ou da hipótese de indução em um contraexemplo mínimo à conjectura. A H3 residual isolada exige uma justificativa para a disponibilidade dessa poda.

Para a folha saindo de $p$, seja $P$ o conjunto das posições atingíveis do pai com grau de entrada pelo menos $n-1+k$ (ou $n-1+k+t$ com os pares de folhas indicados). Se a árvore inteira não cabe, quaisquer dois vértices distintos $a,b$ apontam para algum mesmo vértice em $P$. A cópia que testemunha essa posição evita os dois vértices reservados. Para a folha entrando em $p$, a afirmação vale com todas as setas invertidas.

Todo vértice tem então pelo menos três sucessores em $P$ na orientação considerada. De fato, no conjunto de seus sucessores em $P$, todo vértice tem outro sucessor. Um torneio não vazio com essa propriedade tem pelo menos três vértices. Aplicando a contagem de graus dentro de $P$ obtemos $|P|\ge7$. Portanto, sob a hipótese da poda, até seis posições elegíveis bastam para concluir a imersão. [Reserva e mínimo de sete](Sumner_ReservedPair86.lean)

## Dois testes com a mesma árvore de 17 vértices

A folha retirada é 15, com aresta $8\to15$. Os vizinhos 7 e 16 apontam para o pai 8. O pai 0 tem folhas nos dois sentidos. Os limiares são, respectivamente, 18 e 19. A R83 já dava uma cota de 26 para a árvore inteira, que também vale para a poda. As hipóteses da árvore na H3 foram verificadas na R77. [Árvore e perfil](../77/Sumner_DoubleProfile.lean) · [Cota de 26](../83/Sumner_Family83.lean)

| Torneio | Resultado da reserva | Como se obtém a árvore inteira |
| --- | --- | --- |
| Exemplo da R82, 32 vértices | 22 das 496 duplas não têm sucessor comum com grau de entrada suficiente, tanto para o limiar 18 quanto para 19. A dupla $0,3$ tem como único sucessor comum o sítio 5, de grau de entrada 9. | A poda cabe depois da exclusão de $0,3$. Uma das duas posições reservadas ou outra vaga permite a extensão pela contradição de grau. A dupla $0,3$ e a extensão foram formalizadas. A contagem de 22 é uma verificação exaustiva em Python. |
| Novo exemplo com sete posições elegíveis, 32 vértices | Para cada uma das 496 duplas há uma cópia podada, disjunta da dupla, na qual a última folha está diretamente bloqueada. Quinze cópias certificam todas as duplas e atingem os sete pais elegíveis. | Em cada uma dessas cópias, mover a folha 9 ou 10 permite colocar a folha 15 no sítio liberado. Essa troca preserva as duas reservas e os outros quinze vértices da poda. |

O novo torneio contém o torneio de Paley de ordem sete nos sítios 9 a 15. Após a remoção de qualquer vértice, há um ciclo dirigido que passa por todos os outros. O grau de saída de 9 é três, distinto de 15 e de 16. Assim o exemplo atende às hipóteses do torneio usadas pela H3. Mostra por que buscar sempre uma dupla que exclua todas as cópias diretamente bloqueadas não pode fechar a prova. As trocas ainda funcionam mesmo com os graus de entrada dos pais entre 26 e 28. [Teste da R82](Sumner_PairExample86.lean) · [Exemplo e trocas para todas as duplas](Sumner_SevenParents86.lean) · [Recontagem independente](verify86.py)

## Referências, validação e lacuna

A ordem mínima sete para um torneio em que cada par tem um sucessor comum é clássica, a propriedade $S_2$ de Schütte. O argumento acima aplica essa condição ao conjunto das posições atingíveis de grau suficiente; o exemplo certifica o limiar dentro da configuração de Sumner com as reservas e as cópias podadas. Consultamos os alvos públicos de Sumner e da H3 residual, os resultados do repositório sobre graus, Hall, podas e ciclos após exclusão de um vértice, e a seção de combinatória da Mathlib do projeto. Reutilizamos os lemas do projeto para torneios e contagem de graus e os de cardinalidade dos conjuntos finitos da Mathlib. [Javier, Llano e Zuazua, introdução](https://cdm.ucalgary.ca/article/download/78881/58831/277078) · [Graham e Spencer](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/F6DDB2DE033EE8AD7B5E9BE0EBEDE0D6/S0008439500057842a.pdf)

Os cinco módulos foram compilados com Lean 4.8.0. O comando `#print axioms` foi conferido nos 32 enunciados públicos. O kernel revalidou 91 declarações, e a auditoria identificou somente `propext`, `Quot.sound` e `Classical.choice` entre os axiomas utilizados. A contagem independente em Python lê as máscaras e os rótulos publicados nos arquivos Lean. [Auditoria](Sumner_Audit86.lean) · [Revalidação](Sumner_Replay86.lean) · [Log](verification.log)

O próximo alvo é provar quando, além do limiar de grau, alguma cópia podada coloca uma folha deslocável em um vizinho com a orientação exigida pelo pai e deixa um destino compatível para a troca. A existência dessa incidência sob as hipóteses gerais da H3 continua em aberto.

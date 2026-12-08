type Signal of exception {payload: integer};

func probe(x: integer) => boolean
begin
    let observed = x;
    return observed == 1;
end;

func main() => integer
begin
    var count: integer = 0;
    try
        repeat
            count = count + 1;
            throw Signal {payload = count};
        until probe(count) looplimit 2;
    catch
        when Signal => return count;
    end;
    return 99;
end;

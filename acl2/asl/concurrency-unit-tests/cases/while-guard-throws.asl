type Signal of exception {payload: integer};

func guard_value(x: integer) => boolean
begin
    if x == 1 then
        throw Signal {payload = x};
    end;
    return TRUE;
end;

func main() => integer
begin
    var count: integer = 0;
    while guard_value(count) looplimit 2 do
        count = count + 1;
    end;
    return count;
end;

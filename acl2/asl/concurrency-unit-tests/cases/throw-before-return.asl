type Signal of exception {payload: integer};

func throwing() => integer
begin
    let payload = 17;
    throw Signal {payload = payload};
end;

func main() => integer
begin
    try
        return throwing();
    catch
        when Signal => return 7;
    end;
end;
